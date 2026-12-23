"""
QWIZLY - Learn. Play. Win.
MCQ quiz app (student app + admin panel) in one Streamlit file.

Run locally:   pip install -r requirements.txt && streamlit run app.py

Secrets (Streamlit Cloud: App > Settings > Secrets, local: .streamlit/secrets.toml).
Never put these in GitHub.

    ADMIN_EMAIL = "you@example.com"        # required to open the admin panel
    ADMIN_PASSWORD = "a-long-password"
    DATABASE_URL = "postgresql://..."      # permanent storage; without it a local SQLite file is used

    # optional: "Forgot password" emails
    SMTP_HOST = "smtp.gmail.com"
    SMTP_PORT = 587
    SMTP_USER = "you@gmail.com"
    SMTP_PASSWORD = "gmail-app-password"

    # optional: "Continue with Google"
    [auth]
    redirect_uri = "https://YOUR-APP.streamlit.app/oauth2callback"
    cookie_secret = "long-random-text"
    client_id = "..."
    client_secret = "..."
    server_metadata_url = "https://accounts.google.com/.well-known/openid-configuration"
"""
import base64
import hashlib
import hmac
import html
import io
import json
import os
import queue
import random
import re
import secrets as pysecrets
import smtplib
import sqlite3
import threading
import time
import uuid
import zipfile
from contextlib import contextmanager
from datetime import datetime, time as day_time, timedelta
from email.message import EmailMessage
from pathlib import Path
from urllib.parse import quote
from xml.etree import ElementTree
from zoneinfo import ZoneInfo

import pandas as pd
import streamlit as st

# ------------------------------------------------------------------ settings
TZ = ZoneInfo("Asia/Karachi")
XP_CORRECT, XP_PERFECT, XP_STREAK = 10, 50, 20
BADGE_ABOVE = 85          # "Top Performer" when score is above this
RETAKE_EARNS_XP = False   # True lets students earn quiz XP again on every retake
MIN_PASSWORD = 6
LETTERS = "ABCDE"         # up to 5 options for each question
TEST_TYPES = ["Daily", "Weekly", "Monthly"]
GRADES = [(90, "A+"), (80, "A"), (70, "B"), (60, "C"), (50, "D"), (0, "F")]
REMEMBER_DAYS = 30
LEVELS = ["Easy", "Medium", "Hard"]
CLASSES = [f"Class {n}" for n in range(6, 13)] + ["Entry Test", "CSS", "Job Test Preparation"]
CLASS_SEP = " | "         # a person can be in several classes: "Class 9 | Entry Test"
ROLL_PREFIX = {"student": "STU", "teacher": "TCH"}  # automatic numbers: STU-101, STU-102 ... and TCH-101 ...
SQLITE_FILE = Path(__file__).with_name("qwizly.db")

st.set_page_config(page_title="Qwizly - Learn. Play. Win.", page_icon="🎯", layout="wide",
                   initial_sidebar_state="collapsed")


def secret(name, default=""):
    try:
        value = st.secrets.get(name)
    except Exception:  # no secrets file at all
        value = None
    return value if value not in (None, "") else os.environ.get(name, default)


def now():
    return int(time.time())


def new_id():
    return uuid.uuid4().hex


def today():
    return datetime.now(TZ).date()


def day_start(d):
    return int(datetime(d.year, d.month, d.day, tzinfo=TZ).timestamp())


def when(ts):
    return datetime.fromtimestamp(ts, TZ).strftime("%d %b %Y, %I:%M %p")


def clock(sec):
    sec = max(0, int(sec))
    return f"{sec // 60:02d}:{sec % 60:02d}"


def num(value):
    """7.0 -> 7, 6.50 -> 6.5"""
    return f"{round(float(value), 2):g}"


def grade(score):
    return next(letter for floor, letter in GRADES if score >= floor)


def count(n, word):
    return f"{n} {word}{'' if n == 1 else 's'}"


def esc(text):
    return html.escape(str(text))


def md(text):
    """Make any text safe inside a button label, so 5*3 or $x$ shows as typed."""
    return re.sub(r"([\\`*_{}\[\]()#+\-.!|<>$~:&=])", r"\\\1", " ".join(str(text).split()))


# ------------------------------------------------------------------ database
SCHEMA = [
    """CREATE TABLE IF NOT EXISTS users(id TEXT PRIMARY KEY, name TEXT NOT NULL, email TEXT NOT NULL UNIQUE,
       class_name TEXT NOT NULL DEFAULT '', role TEXT NOT NULL DEFAULT 'student', pw TEXT NOT NULL DEFAULT '',
       verified INTEGER NOT NULL DEFAULT 0, streak INTEGER NOT NULL DEFAULT 0, last_day TEXT NOT NULL DEFAULT '',
       banned INTEGER NOT NULL DEFAULT 0, fails INTEGER NOT NULL DEFAULT 0, locked_until BIGINT NOT NULL DEFAULT 0,
       created_at BIGINT NOT NULL, last_seen BIGINT NOT NULL DEFAULT 0)""",
    """CREATE TABLE IF NOT EXISTS categories(id TEXT PRIMARY KEY, title TEXT NOT NULL, icon TEXT NOT NULL DEFAULT '📘',
       image TEXT NOT NULL DEFAULT '', sort_order INTEGER NOT NULL DEFAULT 0, active INTEGER NOT NULL DEFAULT 1)""",
    """CREATE TABLE IF NOT EXISTS quizzes(id TEXT PRIMARY KEY, category_id TEXT NOT NULL, title TEXT NOT NULL,
       question_count INTEGER NOT NULL, minutes INTEGER NOT NULL, difficulty TEXT NOT NULL,
       randomize INTEGER NOT NULL DEFAULT 1, negative INTEGER NOT NULL DEFAULT 0, status TEXT NOT NULL DEFAULT 'draft',
       created_by TEXT NOT NULL, created_at BIGINT NOT NULL)""",
    """CREATE TABLE IF NOT EXISTS questions(id TEXT PRIMARY KEY, quiz_id TEXT NOT NULL, question TEXT NOT NULL,
       options TEXT NOT NULL, correct INTEGER NOT NULL, explanation TEXT NOT NULL DEFAULT '', pos BIGINT NOT NULL)""",
    # one unfinished attempt per student; the row is removed when it becomes a result
    """CREATE TABLE IF NOT EXISTS attempts(id TEXT PRIMARY KEY, user_id TEXT NOT NULL UNIQUE, quiz_id TEXT NOT NULL,
       quiz_title TEXT NOT NULL, category_id TEXT NOT NULL, questions TEXT NOT NULL, answers TEXT NOT NULL,
       negative INTEGER NOT NULL, started_at BIGINT NOT NULL, deadline BIGINT NOT NULL)""",
    """CREATE TABLE IF NOT EXISTS results(id TEXT PRIMARY KEY, user_id TEXT NOT NULL, quiz_id TEXT NOT NULL,
       quiz_title TEXT NOT NULL, category_id TEXT NOT NULL, score DOUBLE PRECISION NOT NULL, correct INTEGER NOT NULL,
       wrong INTEGER NOT NULL, skipped INTEGER NOT NULL, seconds INTEGER NOT NULL, xp INTEGER NOT NULL,
       xp_note TEXT NOT NULL DEFAULT '', detail TEXT NOT NULL, submitted_at BIGINT NOT NULL)""",
    """CREATE TABLE IF NOT EXISTS otps(email TEXT PRIMARY KEY, code TEXT NOT NULL, expires BIGINT NOT NULL,
       tries INTEGER NOT NULL DEFAULT 0, sent_at BIGINT NOT NULL)""",
    "CREATE TABLE IF NOT EXISTS tokens(hash TEXT PRIMARY KEY, user_id TEXT NOT NULL, expires BIGINT NOT NULL)",
    "CREATE TABLE IF NOT EXISTS settings(k TEXT PRIMARY KEY, v TEXT NOT NULL)",
    # kept apart from users, so photos are only loaded where they are shown
    "CREATE TABLE IF NOT EXISTS profiles(user_id TEXT PRIMARY KEY, photo TEXT NOT NULL DEFAULT '', status TEXT NOT NULL DEFAULT '')",
    # pictures of questions, stored once and shared by papers, attempts and results
    "CREATE TABLE IF NOT EXISTS images(id TEXT PRIMARY KEY, data TEXT NOT NULL)",
    """CREATE TABLE IF NOT EXISTS notices(id TEXT PRIMARY KEY, title TEXT NOT NULL, body TEXT NOT NULL DEFAULT '',
       class_name TEXT NOT NULL DEFAULT '', created_by TEXT NOT NULL, created_at BIGINT NOT NULL,
       expires BIGINT NOT NULL DEFAULT 0)""",
    # questions kept for any paper. Papers take a copy, so a change here never touches a paper or a result
    """CREATE TABLE IF NOT EXISTS bank(id TEXT PRIMARY KEY, category_id TEXT NOT NULL, chapter TEXT NOT NULL DEFAULT '',
       difficulty TEXT NOT NULL, class_name TEXT NOT NULL DEFAULT '', question TEXT NOT NULL, options TEXT NOT NULL,
       correct INTEGER NOT NULL, explanation TEXT NOT NULL DEFAULT '', image TEXT NOT NULL DEFAULT '', print TEXT NOT NULL,
       owner TEXT NOT NULL, created_at BIGINT NOT NULL)""",
    "CREATE INDEX IF NOT EXISTS ix_bank_place ON bank(category_id, chapter)",
    "CREATE INDEX IF NOT EXISTS ix_bank_print ON bank(print)",
    """CREATE TABLE IF NOT EXISTS reports(id TEXT PRIMARY KEY, question_id TEXT NOT NULL, quiz_id TEXT NOT NULL,
       user_id TEXT NOT NULL, reason TEXT NOT NULL, note TEXT NOT NULL DEFAULT '', status TEXT NOT NULL DEFAULT 'open',
       created_at BIGINT NOT NULL, UNIQUE(question_id, user_id))""",
    # daily, weekly and monthly: how much each test type counts, together 100. skip: papers that never count
    """CREATE TABLE IF NOT EXISTS terms(id TEXT PRIMARY KEY, name TEXT NOT NULL, starts BIGINT NOT NULL, ends BIGINT NOT NULL,
       daily DOUBLE PRECISION NOT NULL, weekly DOUBLE PRECISION NOT NULL, monthly DOUBLE PRECISION NOT NULL,
       missed_zero INTEGER NOT NULL DEFAULT 1, pass_mark DOUBLE PRECISION NOT NULL DEFAULT 0, skip TEXT NOT NULL DEFAULT '[]')""",
    """CREATE TABLE IF NOT EXISTS remarks(term_id TEXT NOT NULL, user_id TEXT NOT NULL, remark TEXT NOT NULL,
       PRIMARY KEY(term_id, user_id))""",
    "CREATE INDEX IF NOT EXISTS ix_questions_quiz ON questions(quiz_id)",
    "CREATE INDEX IF NOT EXISTS ix_results_user ON results(user_id)",
    "CREATE INDEX IF NOT EXISTS ix_results_quiz ON results(quiz_id, user_id)",
    "CREATE INDEX IF NOT EXISTS ix_results_time ON results(submitted_at)",
]


# Columns added after the first version. Older databases get them by themselves and keep all data.
REAL0, REAL1 = "DOUBLE PRECISION NOT NULL DEFAULT 0", "DOUBLE PRECISION NOT NULL DEFAULT 1"
NEW_COLUMNS = {
    "users": {"roll_no": "TEXT NOT NULL DEFAULT ''"},
    "quizzes": {"test_type": "TEXT NOT NULL DEFAULT 'Daily'", "marks": REAL1, "minus": REAL0,
                "max_attempts": "INTEGER NOT NULL DEFAULT 0", "opens": "BIGINT NOT NULL DEFAULT 0",
                "closes": "BIGINT NOT NULL DEFAULT 0", "mix_options": "INTEGER NOT NULL DEFAULT 0",
                "classes": "TEXT NOT NULL DEFAULT ''", "watch": "INTEGER NOT NULL DEFAULT 0", "pass_mark": REAL0},
    "questions": {"image": "TEXT NOT NULL DEFAULT ''"},
    "categories": {"classes": "TEXT NOT NULL DEFAULT ''", "students": "TEXT NOT NULL DEFAULT ''"},  # both empty: everyone
    "notices": {"image": "TEXT NOT NULL DEFAULT ''"},
    "attempts": {"test_type": "TEXT NOT NULL DEFAULT 'Daily'", "marks": REAL1, "minus": REAL0,
                 "flags": "TEXT NOT NULL DEFAULT '[]'", "watch": "INTEGER NOT NULL DEFAULT 0",
                 "away": "INTEGER NOT NULL DEFAULT 0", "pass_mark": REAL0},
    "results": {"test_type": "TEXT NOT NULL DEFAULT 'Daily'", "marks": REAL0, "total_marks": REAL0,
                "away": "INTEGER NOT NULL DEFAULT -1",  # -1: leaving the page was not counted
                "pass_mark": REAL0, "cut": "DOUBLE PRECISION NOT NULL DEFAULT -1"},  # marks cut for a wrong answer, -1: not saved
}


def upgrade(run, is_pg):
    for table, columns in NEW_COLUMNS.items():
        if is_pg:
            have = {x[0] for x in run("SELECT column_name FROM information_schema.columns WHERE table_name=? "
                                      "AND table_schema=current_schema()", table).fetchall()}
        else:
            have = {x[1] for x in run(f"PRAGMA table_info({table})").fetchall()}
        for name, kind in columns.items():
            if name not in have:
                run(f"ALTER TABLE {table} ADD COLUMN {name} {kind}")
                if name == "minus":
                    run(f"UPDATE {table} SET minus=0.25 WHERE negative=1")
                if name == "total_marks":
                    run("UPDATE results SET total_marks=correct+wrong+skipped, marks=score*(correct+wrong+skipped)/100")
    run("CREATE UNIQUE INDEX IF NOT EXISTS ux_users_roll ON users(LOWER(roll_no)) WHERE roll_no<>''")
    fill_roll_numbers(run)


def new_rolls(run, role, amount=1, skip=()):
    """The next free automatic numbers. The counter row is locked until the transaction ends, so no number is given twice."""
    prefix = ROLL_PREFIX[role]
    key = f"last_roll_{prefix}"
    run("INSERT INTO settings(k, v) VALUES(?, '100') ON CONFLICT DO NOTHING", key)
    run("UPDATE settings SET v=v WHERE k=?", key)
    last = int(run("SELECT v FROM settings WHERE k=?", key).fetchone()[0])
    taken = {x[0] for x in run("SELECT LOWER(roll_no) FROM users WHERE LOWER(roll_no) LIKE ?", prefix.lower() + "-%").fetchall()}
    taken |= {x.lower() for x in skip}
    out = []
    while len(out) < amount:
        last += 1
        if f"{prefix}-{last}".lower() not in taken:
            out.append(f"{prefix}-{last}")
    run("UPDATE settings SET v=? WHERE k=?", str(last), key)
    return out


def fill_roll_numbers(run):
    """Students and teachers saved without a number get one, oldest account first. Existing numbers never change."""
    for role in ROLL_PREFIX:
        ids = [x[0] for x in run("SELECT id FROM users WHERE role=? AND roll_no='' ORDER BY created_at, id", role).fetchall()]
        pairs = list(zip(ids, new_rolls(run, role, len(ids)))) if ids else []
        for i in range(0, len(pairs), 200):  # one statement for 200 people, because each trip to the server takes time
            part = pairs[i:i + 200]
            run(f"UPDATE users SET roll_no=CASE id {'WHEN ? THEN ? ' * len(part)}ELSE roll_no END "
                f"WHERE id IN ({','.join('?' * len(part))})", *(v for pair in part for v in pair), *(uid for uid, _ in part))


class PgPool:
    """Small PostgreSQL pool that replaces connections the server has closed."""

    def __init__(self, url, size=8):
        import psycopg2
        self.connect = lambda: psycopg2.connect(url, connect_timeout=10)
        self.free, self.slots = queue.LifoQueue(), threading.BoundedSemaphore(size)

    @contextmanager
    def use(self, auto=False):
        """auto=True is for one single statement: no BEGIN and COMMIT, so 1 trip to the server and not 3."""
        with self.slots:
            conn = None
            try:
                conn, used = self.free.get_nowait()
                if time.time() - used > 30:
                    try:
                        conn.cursor().execute("SELECT 1")
                        conn.rollback()
                    except Exception:
                        conn = None
            except queue.Empty:
                pass
            conn = conn or self.connect()
            try:
                conn.autocommit = auto
                yield conn
                if not auto:
                    conn.commit()
            except BaseException:
                try:
                    if not auto:
                        conn.rollback()
                    elif conn.closed == 0:
                        conn.cursor().execute("SELECT 1")
                except Exception:
                    conn.close()
                raise
            finally:
                if not conn.closed:
                    self.free.put((conn, time.time()))


@st.cache_resource(show_spinner=False)
def db_pool(url):  # a new name when PgPool changes, so a running app does not keep the old pool
    return PgPool(url)


@contextmanager
def tx(auto=False):
    """One transaction. Gives run(sql, *args) -> cursor. SQL uses ? on both databases."""
    url = secret("DATABASE_URL")
    if url:
        with db_pool(url).use(auto) as conn:
            def run(sql, *args):
                cur = conn.cursor()
                cur.execute(sql.replace("?", "%s"), args)
                return cur
            yield run
    else:
        conn = sqlite3.connect(SQLITE_FILE, timeout=20)
        try:
            with conn:
                yield lambda sql, *args: conn.execute(sql, args)
        finally:
            conn.close()


def dicts(cur):
    names = [c[0] for c in cur.description]
    return [dict(zip(names, row)) for row in cur.fetchall()]


def rows(sql, *args):
    try:
        with tx(auto=True) as run:
            return dicts(run(sql, *args))
    except Exception as error:
        # Neon closes sleeping connections. A read is safe to try again on a new one.
        if type(error).__name__ not in ("OperationalError", "InterfaceError") or not secret("DATABASE_URL"):
            raise
        with tx(auto=True) as run:
            return dicts(run(sql, *args))


def one(sql, *args):
    found = rows(sql, *args)
    return found[0] if found else None


def execute(sql, *args):
    with tx(auto=True) as run:
        return run(sql, *args).rowcount


# ------------------------------------------------------------------ starter content
# question | correct answer | three wrong answers | explanation
STARTER = [
    ("General Knowledge", "🌍", "World Basics", "Easy", """
Which is the largest ocean on Earth?|Pacific Ocean|Atlantic Ocean|Indian Ocean|Arctic Ocean|The Pacific covers about one third of the Earth's surface.
What is the capital of Japan?|Tokyo|Kyoto|Osaka|Seoul|Tokyo is the capital; Kyoto was the capital in the past.
Which is the highest mountain above sea level?|Mount Everest|K2|Nanga Parbat|Kangchenjunga|Everest is about 8,849 m high. K2 is second.
How many days are there in a leap year?|366|365|364|367|The extra day is 29 February.
Which planet is called the Red Planet?|Mars|Venus|Jupiter|Mercury|Iron oxide (rust) gives Mars its red colour.
Where is the headquarters of the United Nations?|New York|Geneva|London|Paris|The main headquarters is in New York City.
What is the currency of the United Kingdom?|Pound sterling|Euro|Dollar|Franc|The UK uses the pound sterling.
How many rings are on the Olympic flag?|5|4|6|7|The five rings stand for five inhabited parts of the world.
Which is the smallest country by area?|Vatican City|Monaco|San Marino|Maldives|Vatican City is less than half a square kilometre.
Which is the largest hot desert in the world?|Sahara|Thar|Gobi|Kalahari|The Sahara covers most of North Africa."""),
    ("Science", "🔬", "Everyday Science", "Easy", """
Which gas do plants take in for photosynthesis?|Carbon dioxide|Oxygen|Nitrogen|Hydrogen|Plants use carbon dioxide and water to make glucose.
What is the chemical symbol of gold?|Au|Ag|Go|Gd|Au comes from the Latin word aurum.
What is the SI unit of force?|Newton|Joule|Watt|Pascal|One newton gives 1 kg an acceleration of 1 m/s².
Which organ pumps blood around the body?|Heart|Lungs|Liver|Kidney|The heart pumps blood through the blood vessels.
At sea level, pure water boils at what temperature?|100 °C|90 °C|80 °C|120 °C|At normal atmospheric pressure water boils at 100 °C.
What is the powerhouse of the cell?|Mitochondrion|Nucleus|Ribosome|Vacuole|Mitochondria release energy during respiration.
Which particle has a negative charge?|Electron|Proton|Neutron|Nucleus|Protons are positive and neutrons are neutral.
Which gas makes up most of the Earth's atmosphere?|Nitrogen|Oxygen|Carbon dioxide|Argon|Nitrogen is about 78 percent of dry air.
What is the pH of pure water at 25 °C?|7|0|5|14|A pH of 7 is neutral.
Which device measures electric current?|Ammeter|Voltmeter|Barometer|Thermometer|An ammeter is connected in series in the circuit."""),
    ("Math", "➗", "Math Warm-up", "Medium", """
What is 15% of 200?|30|15|25|35|0.15 × 200 = 30.
What is the square root of 144?|12|11|14|16|12 × 12 = 144.
If 3x + 5 = 20, what is x?|5|3|6|15|3x = 15, so x = 5.
What is the sum of the angles of a triangle?|180°|90°|270°|360°|In plane geometry the three angles add up to 180°.
Which of these is a prime number?|29|21|27|33|29 has no factors other than 1 and itself.
What is the area of a rectangle 8 cm long and 5 cm wide?|40 cm²|13 cm²|26 cm²|45 cm²|Area = length × width = 40 cm².
What is 2 to the power 5?|32|10|16|64|2 × 2 × 2 × 2 × 2 = 32.
What is the average of 4, 8 and 12?|8|6|10|12|(4 + 8 + 12) ÷ 3 = 8.
What is 3/4 as a decimal?|0.75|0.34|0.43|1.33|3 ÷ 4 = 0.75.
What is the LCM of 4 and 6?|12|2|10|24|12 is the smallest number that both divide."""),
    ("English", "📖", "Grammar Essentials", "Easy", """
Choose the correct sentence.|She goes to school.|She go to school.|She going to school.|She gone to school.|A singular subject takes "goes" in the present simple.
What is the plural of "child"?|children|childs|childes|childrens|Children is an irregular plural.
Which word is a synonym of "happy"?|joyful|angry|tired|gloomy|Joyful means very happy.
Which word is an antonym of "ancient"?|modern|old|antique|historic|Ancient means very old, modern means new.
What is the past tense of "go"?|went|goed|gone|going|Gone is the past participle, went is the past tense.
Which word is an adjective in "a beautiful garden"?|beautiful|garden|a|none of them|Beautiful describes the noun garden.
Choose the correct article: "___ honest man".|an|a|the only|no article|Honest starts with a vowel sound because the h is silent.
Which spelling is correct?|necessary|neccessary|necesary|neccesary|One c and two s.
Fill in the blank: "He is good ___ math."|at|in to|on|of|We say "good at" something.
Which word is an adverb?|quickly|quick|quickness|quicker|Quickly tells how an action is done."""),
    ("Pakistan Studies", "🏛️", "Know Pakistan", "Easy", """
When did Pakistan become independent?|14 August 1947|23 March 1940|14 August 1956|6 September 1965|Independence Day is celebrated on 14 August.
Who was the first Governor-General of Pakistan?|Muhammad Ali Jinnah|Liaquat Ali Khan|Khawaja Nazimuddin|Ghulam Muhammad|Quaid-e-Azam held the office from August 1947 to September 1948.
Who was the first Prime Minister of Pakistan?|Liaquat Ali Khan|Khawaja Nazimuddin|Muhammad Ali Jinnah|Huseyn Shaheed Suhrawardy|He served from 1947 until 1951.
What is the capital of Pakistan?|Islamabad|Karachi|Lahore|Rawalpindi|Karachi was the first capital.
What is the national flower of Pakistan?|Jasmine|Rose|Tulip|Sunflower|Jasmine is called Chambeli in Urdu.
Who wrote the national anthem of Pakistan?|Hafeez Jalandhari|Allama Iqbal|Faiz Ahmed Faiz|Ahmad Faraz|Ahmed G. Chagla composed the music.
What is the highest mountain in Pakistan?|K2|Nanga Parbat|Rakaposhi|Tirich Mir|K2 is 8,611 m high.
Which is the longest river of Pakistan?|Indus|Jhelum|Chenab|Ravi|The Indus flows into the Arabian Sea.
In which city was the Lahore Resolution passed in 1940?|Lahore|Karachi|Delhi|Dhaka|It was passed at the Muslim League session in Lahore.
What is the national animal of Pakistan?|Markhor|Snow leopard|Ibex|Lion|The markhor is a wild goat with spiral horns."""),
    ("Islamiyat", "🕌", "Islamic Basics", "Easy", """
How many pillars of Islam are there?|5|4|6|7|Shahadah, Salah, Zakat, Sawm and Hajj.
How many surahs are in the Holy Quran?|114|110|120|99|The Quran has 114 surahs.
Which is the first surah of the Holy Quran?|Al-Fatihah|Al-Baqarah|Al-Ikhlas|An-Nas|Al-Fatihah means The Opening.
In which month do Muslims fast?|Ramadan|Shawwal|Muharram|Rajab|Fasting in Ramadan is one of the five pillars.
In which city was the Prophet Muhammad ﷺ born?|Makkah|Madinah|Taif|Jerusalem|He was born in Makkah and later migrated to Madinah.
How many obligatory prayers are there in a day?|5|3|4|6|Fajr, Zuhr, Asr, Maghrib and Isha.
Which is the longest surah of the Holy Quran?|Al-Baqarah|Aal-e-Imran|An-Nisa|Al-Kawthar|Al-Baqarah has 286 verses.
What is the migration from Makkah to Madinah called?|Hijrah|Hajj|Umrah|Miraj|The Islamic calendar counts years from the Hijrah.
Who was the first Caliph of Islam?|Hazrat Abu Bakr (RA)|Hazrat Umar (RA)|Hazrat Usman (RA)|Hazrat Ali (RA)|He was the first of the four Rightly Guided Caliphs.
Hajj is performed in which Islamic month?|Dhul-Hijjah|Ramadan|Shaban|Safar|Hajj takes place in the 12th month of the Islamic calendar."""),
]


def hash_pw(password):
    salt = pysecrets.token_bytes(16)
    key = hashlib.scrypt(password.encode(), salt=salt, n=2 ** 14, r=8, p=1)
    return salt.hex() + ":" + key.hex()


def check_pw(password, stored):
    salt, _, key = (stored or "00:00").partition(":")
    test = hashlib.scrypt(password.encode(), salt=bytes.fromhex(salt), n=2 ** 14, r=8, p=1)
    return bool(stored) and hmac.compare_digest(test.hex(), key)


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


@st.cache_resource(show_spinner=False)
def init_db(url, admin_email, admin_password, tables):
    """Create tables, starter quizzes (once) and the admin from secrets.

    The result is cached. `tables` changes with every new table or column, so an updated
    app.py upgrades the database at once, also when the app was not rebooted."""
    with tx() as run:
        if not url:
            run("PRAGMA journal_mode=WAL")
        for statement in SCHEMA:
            run(statement)
        upgrade(run, bool(url))
        if run("INSERT INTO settings(k, v) VALUES('seeded', '1') ON CONFLICT DO NOTHING").rowcount == 1:
            for n, (cat, icon, title, level, block) in enumerate(STARTER):
                cat_id, quiz_id = new_id(), new_id()
                run("INSERT INTO categories(id, title, icon, sort_order) VALUES(?,?,?,?)", cat_id, cat, icon, n + 1)
                run("""INSERT INTO quizzes(id, category_id, title, question_count, minutes, difficulty, status,
                       created_by, created_at) VALUES(?,?,?,?,?,?,?,?,?)""",
                    quiz_id, cat_id, title, 10, 10, level, "published", "system", now() - n)
                for i, line in enumerate(block.strip().splitlines()):
                    text, right, *wrong, why = line.split("|")
                    options = [right] + wrong
                    random.Random(n * 100 + i).shuffle(options)
                    run("INSERT INTO questions(id, quiz_id, question, options, correct, explanation, pos) "
                        "VALUES(?,?,?,?,?,?,?)", new_id(), quiz_id, text, json.dumps(options),
                        options.index(right), why, i)
        email = admin_email.strip().lower()
        if email and admin_password:
            found = dicts(run("SELECT id, role FROM users WHERE email=?", email))
            seen = next(iter(dicts(run("SELECT v FROM settings WHERE k='admin_secret'"))), None)
            if not found:
                run("INSERT INTO users(id, name, email, role, pw, verified, created_at) VALUES(?,?,?,?,?,1,?)",
                    new_id(), "Admin", email, "admin", hash_pw(admin_password), now())
            elif found[0]["role"] != "admin" or not (seen and check_pw(admin_password, seen["v"])):
                run("UPDATE users SET role='admin', pw=?, verified=1, banned=0 WHERE id=?",
                    hash_pw(admin_password), found[0]["id"])
                run("DELETE FROM tokens WHERE user_id=?", found[0]["id"])
            if not (seen and check_pw(admin_password, seen["v"])):
                run("INSERT INTO settings(k, v) VALUES('admin_secret', ?) ON CONFLICT(k) DO UPDATE SET v=excluded.v",
                    hash_pw(admin_password))
    return True


# ------------------------------------------------------------------ accounts
def valid_email(email):
    return bool(re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email)) and len(email) <= 200


def valid_roll(roll):
    return bool(re.fullmatch(r"[A-Za-z0-9._-]{1,40}", roll))


def check_person(name, email, roll):
    """Returns an error text or None."""
    if not 2 <= len(name) <= 80:
        return "Enter the full name (2 to 80 letters)."
    if roll and not valid_roll(roll):
        return "Roll No can only have letters, numbers, dot, dash and underscore."
    if email and not valid_email(email):
        return "Enter a valid email address."
    return None


def real_email(user):
    """Accounts without an email hold '#id' in that column, because it must be unique."""
    return "" if user["email"].startswith("#") else user["email"]


def login_name(user):
    return user["roll_no"] or real_email(user)


def sign_up(name, email, password, class_name, roll="", role="student"):
    """Create a student or teacher. An empty roll gets the next automatic number. Returns (user_id, error)."""
    name, email, roll = " ".join(name.split()), email.strip().lower(), roll.strip()
    error = check_person(name, email, roll)
    if error:
        return None, error
    if len(password) < MIN_PASSWORD:
        return None, f"Password must be at least {MIN_PASSWORD} characters."
    taken = "This Roll No or email already has an account. Please log in."
    if email and email == str(secret("ADMIN_EMAIL")).strip().lower():
        return None, taken
    uid, hashed = new_id(), hash_pw(password)
    with tx() as run:
        roll = roll or new_rolls(run, role)[0]
        made = run("INSERT INTO users(id, name, email, roll_no, class_name, role, pw, created_at) VALUES(?,?,?,?,?,?,?,?) "
                   "ON CONFLICT DO NOTHING", uid, name, email or "#" + uid, roll, class_name.strip(), role, hashed, now()).rowcount
    return (uid, None) if made else (None, taken)


def log_in(who, password):
    """Returns (user_id, error). Locks for 10 minutes after 8 wrong passwords."""
    who = who.strip().lower()
    user = one("SELECT * FROM users WHERE " + ("email=?" if "@" in who else "LOWER(roll_no)=? AND roll_no<>''"), who)
    if user and user["locked_until"] > now():
        return None, "Too many wrong tries. Please wait 10 minutes and try again."
    good = check_pw(password, user["pw"] if user else "")
    if not good:
        if user:
            fails = user["fails"] + 1
            execute("UPDATE users SET fails=?, locked_until=? WHERE id=?",
                    0 if fails >= 8 else fails, now() + 600 if fails >= 8 else 0, user["id"])
        return None, "Roll No, email or password is wrong. / غلط رول نمبر یا پاس ورڈ"
    if user["banned"]:
        return None, "This account is blocked. Please contact your admin."
    execute("UPDATE users SET fails=0, locked_until=0 WHERE id=?", user["id"])
    return user["id"], None


def google_user(email, name):
    """Find or create the account for a verified Google email."""
    email = email.strip().lower()
    user = one("SELECT * FROM users WHERE email=?", email)
    if not user:
        with tx() as run:
            run("INSERT INTO users(id, name, email, roll_no, verified, created_at) VALUES(?,?,?,?,1,?) ON CONFLICT DO NOTHING",
                new_id(), (name or email.split("@")[0])[:60], email, new_rolls(run, "student")[0], now())
        user = one("SELECT * FROM users WHERE email=?", email)
    elif not user["verified"]:
        # Someone may have signed up with an email they do not own: the real owner takes over.
        with tx() as run:
            run("UPDATE users SET verified=1, pw='' WHERE id=?", user["id"])
            run("DELETE FROM tokens WHERE user_id=?", user["id"])
    return user


def smtp_ready():
    return all(secret(k) for k in ("SMTP_HOST", "SMTP_USER", "SMTP_PASSWORD"))


def send_otp(email):
    """Returns an error text or None. Never tells whether the email has an account."""
    email = email.strip().lower()
    if not valid_email(email):
        return "Enter a valid email address."
    old = one("SELECT sent_at FROM otps WHERE email=?", email)
    if old and now() - old["sent_at"] < 60:
        return "A code was just sent. Please wait one minute."
    code = f"{pysecrets.randbelow(10 ** 6):06d}"
    execute("INSERT INTO otps(email, code, expires, tries, sent_at) VALUES(?,?,?,0,?) ON CONFLICT(email) DO UPDATE "
            "SET code=excluded.code, expires=excluded.expires, tries=0, sent_at=excluded.sent_at",
            email, sha(email + code), now() + 600, now())
    if not one("SELECT id FROM users WHERE email=?", email):
        return None
    msg = EmailMessage()
    msg["Subject"], msg["From"], msg["To"] = "Your Qwizly code", secret("SMTP_USER"), email
    msg.set_content(f"Your Qwizly password reset code is {code}\nIt works for 10 minutes.\n\n"
                    "If you did not ask for it, you can ignore this email.")
    try:
        with smtplib.SMTP(secret("SMTP_HOST"), int(secret("SMTP_PORT", 587)), timeout=15) as server:
            server.starttls()
            server.login(secret("SMTP_USER"), secret("SMTP_PASSWORD"))
            server.send_message(msg)
    except Exception:
        execute("DELETE FROM otps WHERE email=?", email)
        return "The email could not be sent. Please try later or ask your admin."
    return None


def reset_with_otp(email, code, password):
    email = email.strip().lower()
    if len(password) < MIN_PASSWORD:
        return f"Password must be at least {MIN_PASSWORD} characters."
    # count the try first, so parallel guesses cannot pass the limit
    if not execute("UPDATE otps SET tries=tries+1 WHERE email=? AND tries<5 AND expires>?", email, now()):
        return "This code has expired. Please ask for a new one."
    row = one("SELECT code FROM otps WHERE email=?", email)
    if not row or not hmac.compare_digest(row["code"], sha(email + code.strip())):
        return "The code is wrong."
    with tx() as run:
        run("UPDATE users SET pw=?, verified=1, fails=0, locked_until=0 WHERE email=?", hash_pw(password), email)
        run("DELETE FROM tokens WHERE user_id IN (SELECT id FROM users WHERE email=?)", email)
        run("DELETE FROM otps WHERE email=?", email)
    return None


def cookie_js(value, max_age):
    st.session_state.cookie = (f'<div></div><script>document.cookie="qwizly_token={value}; path=/; '
                               f'max-age={max_age}; SameSite=Lax"+(location.protocol==="https:"?"; Secure":"");</script>')


def give_token(uid, seconds):
    """Let this browser open the app again without a login, for a limited time."""
    token = pysecrets.token_urlsafe(32)
    execute("INSERT INTO tokens(hash, user_id, expires) VALUES(?,?,?)", sha(token), uid, now() + seconds)
    st.session_state.token, st.session_state.token_until = token, now() + seconds
    cookie_js(token, seconds)


def begin_session(uid, remember=False):
    st.session_state.uid = uid
    st.session_state.page = "home"
    if remember:
        give_token(uid, REMEMBER_DAYS * 86400)


def cookie_token():
    try:
        return st.context.cookies.get("qwizly_token", "")
    except Exception:
        return ""


def google_on():
    try:
        return "auth" in st.secrets
    except Exception:
        return False


def google_email():
    """Verified email of the person signed in with Google, or ''."""
    if not google_on():
        return ""
    try:
        if st.user.is_logged_in and st.user.get("email_verified") in (True, "true"):
            return st.user.get("email") or ""
    except Exception:
        pass
    return ""


def log_out():
    for token in (st.session_state.get("token"), cookie_token()):
        if token:
            execute("DELETE FROM tokens WHERE hash=?", sha(token))
    was_google = bool(google_email())
    st.session_state.clear()
    st.session_state.splash_done = True
    st.session_state.signed_out = True
    cookie_js("", 0)
    if was_google:
        st.logout()


def current_user():
    """Read the user fresh on every run, so bans and role changes work at once."""
    ss = st.session_state
    if "uid" not in ss and not ss.get("signed_out"):
        token = cookie_token()
        row = one("SELECT user_id, expires FROM tokens WHERE hash=? AND expires>?", sha(token), now()) if token else None
        if row:
            begin_session(row["user_id"])
            ss.token, ss.token_until = token, row["expires"]
            ss.quiz_token = row["expires"] - now() < 86400  # a short login that ends with the quiz
            a = open_attempt(row["user_id"])
            if a and now() < a["deadline"]:  # the page was reloaded during a quiz: go straight back to it
                go("play", q_index=a["answers"].index(None) if None in a["answers"] else 0)
    if "uid" not in ss and google_email():
        begin_session(google_user(google_email(), st.user.get("name"))["id"])
    if "uid" not in ss:
        return None
    user = one("SELECT * FROM users WHERE id=?", ss.uid)
    if not user or user["banned"]:
        del ss["uid"]
        ss.signed_out = True
        ss.auth_error = "This account is blocked or was removed. Please contact your admin."
        return None
    if now() - user["last_seen"] > 600:
        execute("UPDATE users SET last_seen=? WHERE id=?", now(), user["id"])
    return user


# ------------------------------------------------------------------ quiz engine
def open_attempt(uid):
    a = one("SELECT * FROM attempts WHERE user_id=?", uid)
    if a:
        for k in ("questions", "answers", "flags"):
            a[k] = json.loads(a[k])
    return a


FIXED_ORDER = re.compile(r"\b(above|below|these|those|both|neither|all of|none of|[a-e] (?:and|&|or) [a-e])\b", re.I)


def quiz_state(quiz):
    """closed, upcoming, ended or open."""
    if quiz["status"] != "published":
        return "closed"
    if quiz["opens"] and now() < quiz["opens"]:
        return "upcoming"
    return "ended" if quiz["closes"] and now() >= quiz["closes"] else "open"


def split_classes(class_name):
    """'Class 9 | Entry Test' -> ['Class 9', 'Entry Test']"""
    return [c.strip() for c in class_name.split(CLASS_SEP) if c.strip()]


def join_classes(names):
    return CLASS_SEP.join(dict.fromkeys(n for n in names if n))


def for_class(classes, class_name):
    """Is a paper for one of this person's classes? An empty list means every class."""
    mine = {c.casefold() for c in split_classes(class_name)}
    return not classes or any(c.casefold() in mine for c in json.loads(classes))


def in_audience(classes, students, person):
    """May this person see a category? It is for everyone, or for the chosen classes and the chosen students."""
    if not classes and not students:
        return True
    return person["id"] in json.loads(students or "[]") or bool(classes and for_class(classes, person["class_name"]))


def paper_is_for(quiz, person):
    """The category and the paper must both be for this student. `quiz` comes with cat_classes and cat_students."""
    return in_audience(quiz["cat_classes"], quiz["cat_students"], person) and for_class(quiz["classes"], person["class_name"])


def make_questions(quiz, bank):
    """Pick this student's questions. Fewer than the full paper always means a random set."""
    size = quiz["question_count"]
    if 0 < size < len(bank):
        picked = set(random.sample(range(len(bank)), size))
        bank = [b for n, b in enumerate(bank) if n in picked]
    if quiz["randomize"]:
        random.shuffle(bank)
    chosen = []
    for b in bank:
        options, correct = json.loads(b["options"]), b["correct"]
        # options like "All of the above" or "Both A and B" only make sense in their own order
        if quiz["mix_options"] and not any(FIXED_ORDER.search(o) for o in options):
            order = random.sample(range(len(options)), len(options))
            options, correct = [options[k] for k in order], order.index(correct)
        chosen.append({"i": b["id"], "q": b["question"], "o": options, "c": correct, "e": b["explanation"],
                       **({"m": b["image"]} if b["image"] else {})})
    return chosen


def start_attempt(uid, quiz_id):
    """Start a quiz. If another one is already running, that one is returned."""
    old = open_attempt(uid)
    if old and now() >= old["deadline"]:  # a forgotten quiz must not block the next one
        finish_attempt(uid)
    quiz = one("SELECT q.*, c.classes AS cat_classes, c.students AS cat_students FROM quizzes q "
               "JOIN categories c ON c.id=q.category_id WHERE q.id=? AND c.active=1", quiz_id)
    who = one("SELECT id, class_name, role FROM users WHERE id=?", uid)
    if quiz and quiz_state(quiz) == "open" and (who["role"] != "student" or paper_is_for(quiz, who)):
        used = one("SELECT COUNT(*) AS n FROM results WHERE user_id=? AND quiz_id=?", uid, quiz_id)["n"]
        chosen = make_questions(quiz, rows("SELECT id, question, options, correct, explanation, image FROM questions "
                                           "WHERE quiz_id=? ORDER BY pos, id", quiz_id))
        if chosen and (not quiz["max_attempts"] or used < quiz["max_attempts"]):
            t = now()
            execute("""INSERT INTO attempts(id, user_id, quiz_id, quiz_title, category_id, questions, answers, negative,
                       marks, minus, test_type, watch, pass_mark, started_at, deadline) VALUES(?,?,?,?,?,?,?,0,?,?,?,?,?,?,?)
                       ON CONFLICT DO NOTHING""",
                    new_id(), uid, quiz_id, quiz["title"], quiz["category_id"], json.dumps(chosen),
                    json.dumps([None] * len(chosen)), quiz["marks"], quiz["minus"], quiz["test_type"], quiz["watch"], quiz["pass_mark"], t,
                    t + quiz["minutes"] * 60)
    return open_attempt(uid)


def save_answer(uid, attempt_id, index, choice):
    """choice None clears the answer."""
    a = open_attempt(uid)
    if a and a["id"] == attempt_id and now() < a["deadline"]:
        a["answers"][index] = choice
        execute("UPDATE attempts SET answers=? WHERE id=?", json.dumps(a["answers"]), attempt_id)


def flag_question(uid, attempt_id, index):
    """Mark a question to look at again, or take the mark away."""
    a = open_attempt(uid)
    if a and a["id"] == attempt_id:
        flags = sorted(set(a["flags"]) ^ {index})
        execute("UPDATE attempts SET flags=? WHERE id=?", json.dumps(flags), attempt_id)


def count_away(attempt_id):
    execute("UPDATE attempts SET away=away+1 WHERE id=? AND watch=1 AND deadline>?", attempt_id, now())


def finish_attempt(uid):
    """Grade on the server and save the result once. Returns the result id."""
    a = open_attempt(uid)
    if not a:
        return None
    total = len(a["questions"])
    correct = sum(ans == q["c"] for q, ans in zip(a["questions"], a["answers"]))
    skipped = sum(ans is None for ans in a["answers"])
    wrong = total - correct - skipped
    total_marks = total * a["marks"]
    marks = max(0, correct * a["marks"] - wrong * a["minus"])
    score = round(marks / total_marks * 100, 1)
    ended = min(now(), a["deadline"])
    seconds = ended - a["started_at"]
    with tx() as run:
        # deleting the attempt is the guard: a double click finds nothing left to grade
        if run("DELETE FROM attempts WHERE id=?", a["id"]).rowcount != 1:
            return a["id"]
        user = dicts(run("SELECT streak, last_day FROM users WHERE id=?", uid))[0]
        first = not run("SELECT id FROM results WHERE user_id=? AND quiz_id=? LIMIT 1", uid, a["quiz_id"]).fetchone()
        xp, notes = 0, []
        if first or RETAKE_EARNS_XP:
            xp = correct * XP_CORRECT
            notes.append(f"{correct} correct +{xp} XP")
            if correct == total:
                xp += XP_PERFECT
                notes.append(f"perfect score +{XP_PERFECT} XP")
        else:
            notes.append("Retake: quiz XP counts on the first try only")
        d = datetime.fromtimestamp(ended, TZ).date()
        if correct and user["last_day"] != str(d):
            going = user["last_day"] == str(d - timedelta(days=1))
            streak = user["streak"] + 1 if going else 1
            if going:
                xp += XP_STREAK
                notes.append(f"{streak} day streak +{XP_STREAK} XP")
            run("UPDATE users SET streak=?, last_day=? WHERE id=?", streak, str(d), uid)
        detail = [{**q, "a": ans} for q, ans in zip(a["questions"], a["answers"])]
        run("INSERT INTO results(id, user_id, quiz_id, quiz_title, category_id, score, correct, wrong, skipped, seconds,"
            " xp, xp_note, detail, submitted_at, marks, total_marks, test_type, away, pass_mark, cut) "
            "VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", a["id"], uid, a["quiz_id"],
            a["quiz_title"], a["category_id"], score, correct, wrong, skipped, seconds, xp, ", ".join(notes),
            json.dumps(detail), ended, round(marks, 2), total_marks, a["test_type"],
            a["away"] if a["watch"] else -1, a["pass_mark"], a["minus"])
    return a["id"]


def pass_text(r):
    """'Pass' or 'Fail', or '' when the paper has no pass mark. A score exactly on the pass mark passes."""
    return ("Pass" if r["score"] >= r["pass_mark"] else "Fail") if r["pass_mark"] else ""


def new_correct(d, question):
    """Where the right option of the corrected question is on one answer sheet, or None if it cannot be told.

    The options of a sheet can be in another order, so they are compared by their text."""
    options = json.loads(question["options"])
    right = options[question["correct"]]
    if right in d["o"]:
        return d["o"].index(right)
    # the text of the right option was corrected too: it is the only one that does not match
    lost, fresh = [o for o in d["o"] if o not in options], [o for o in options if o not in d["o"]]
    return d["o"].index(lost[0]) if len(lost) == 1 and len(fresh) == 1 else None


def mark_again(question_id):
    """Use the corrected answer of one question in every saved result of its paper. Returns (changed, not possible)."""
    changed = unclear = 0
    with tx() as run:
        question = next(iter(dicts(run("SELECT * FROM questions WHERE id=?", question_id))), None)
        quiz = question and next(iter(dicts(run("SELECT minus FROM quizzes WHERE id=?", question["quiz_id"]))), None)
        if not quiz:
            return 0, 0
        for a in dicts(run("SELECT id, questions FROM attempts WHERE quiz_id=?", question["quiz_id"])):  # still running
            sheet = json.loads(a["questions"])
            for d in sheet:
                if d["i"] == question_id and (c := new_correct(d, question)) is not None:
                    d.update(c=c, e=question["explanation"])
            run("UPDATE attempts SET questions=? WHERE id=?", json.dumps(sheet), a["id"])
        for x in dicts(run("SELECT * FROM results WHERE quiz_id=?", question["quiz_id"])):
            sheet = json.loads(x["detail"])
            d = next((d for d in sheet if d.get("i") == question_id), None)
            if not d:
                continue
            c = new_correct(d, question)
            if c is None:
                unclear += 1
                continue
            if c == d["c"]:
                continue
            d.update(c=c, e=question["explanation"])
            total, each = len(sheet), x["total_marks"] / len(sheet)
            cut = x["cut"]
            if cut < 0:  # results of older versions do not have it, so it is worked out from the marks
                cut = (x["correct"] * each - x["marks"]) / x["wrong"] if x["wrong"] and x["marks"] else quiz["minus"]
            good = sum(d["a"] == d["c"] for d in sheet)
            wrong = total - good - x["skipped"]
            marks = max(0, good * each - wrong * cut)
            xp, note = x["xp"], x["xp_note"]
            if not note.startswith("Retake"):
                xp += (good - x["correct"]) * XP_CORRECT + ((good == total) - (x["correct"] == total)) * XP_PERFECT
                note = ", ".join([f"{good} correct +{good * XP_CORRECT} XP"] +
                                 ([f"perfect score +{XP_PERFECT} XP"] if good == total else []) +
                                 [part for part in note.split(", ") if "streak" in part])
            run("UPDATE results SET detail=?, correct=?, wrong=?, marks=?, score=?, xp=?, xp_note=? WHERE id=?", json.dumps(sheet),
                good, wrong, round(marks, 2), round(marks / x["total_marks"] * 100, 1), xp, note, x["id"])
            changed += 1
    return changed, unclear


def finish_expired():
    """Grade every attempt whose time is over, also when the student never came back."""
    for x in rows("SELECT user_id FROM attempts WHERE deadline<=?", now()):
        finish_attempt(x["user_id"])


def user_stats(uid):
    r = one("SELECT COUNT(*) AS taken, COALESCE(SUM(xp),0) AS xp, COALESCE(SUM(correct),0) AS good, "
            "COALESCE(SUM(correct+wrong+skipped),0) AS total FROM results WHERE user_id=?", uid)
    return {"xp": int(r["xp"]), "taken": r["taken"],
            "accuracy": round(100 * int(r["good"]) / int(r["total"])) if r["total"] else 0}


def live_streak(user):
    d = today()
    return user["streak"] if user["last_day"] in (str(d), str(d - timedelta(days=1))) else 0


def level_of(xp):
    """Level 2 needs 100 XP, level 3 needs 400, level 4 needs 900... Returns (level, percent to next, XP missing)."""
    level = int((xp / 100) ** 0.5) + 1
    low, high = 100 * (level - 1) ** 2, 100 * level ** 2
    return level, round(100 * (xp - low) / (high - low)), high - xp


def badges(taken, xp, streak, scores, subjects):
    """(icon, name, how to get it, earned)"""
    return [("🚀", "First step", "Finish your first quiz", taken >= 1),
            ("🎯", "Perfect", "Score 100% in a quiz", 100 in scores),
            ("🔥", "On fire", "Reach a 7 day streak", streak >= 7),
            ("📚", "Hard worker", "Finish 25 quizzes", taken >= 25),
            ("🧭", "All-rounder", "Take quizzes in 5 subjects", subjects >= 5),
            ("⭐", "Consistent", "Score 80% or more in 10 quizzes", sum(x >= 80 for x in scores) >= 10),
            ("🏅", "1,000 XP", "Earn 1,000 XP", xp >= 1000),
            ("👑", "5,000 XP", "Earn 5,000 XP", xp >= 5000)]


def mistakes(user, quiz_id=None):
    """Questions the student got wrong or skipped in the latest attempt of each paper whose answers may be seen."""
    quizzes = {q["id"]: q for q in live_quizzes(user)}
    seen, out = set(), {}
    for r in rows("SELECT quiz_id, detail FROM results WHERE user_id=? AND (?='' OR quiz_id=?) ORDER BY submitted_at DESC LIMIT 60",
                  user["id"], quiz_id or "", quiz_id or ""):
        if r["quiz_id"] in seen or not review_open(quizzes.get(r["quiz_id"])):
            continue
        seen.add(r["quiz_id"])
        for d in json.loads(r["detail"]):
            if d["a"] != d["c"]:
                out.setdefault(d.get("i") or d["q"], d)
    return list(out.values())


def period_start(period):
    d = today()
    if period == "Weekly":
        monday = day_start(d - timedelta(days=d.weekday()))
        reset = one("SELECT v FROM settings WHERE k='weekly_reset'")
        return max(monday, int(reset["v"]) if reset else 0)
    return day_start(d.replace(day=1)) if period == "Monthly" else 0


def leaderboard(period, class_name=""):
    board = rows("""SELECT u.id, u.name, u.class_name, SUM(r.xp) AS xp, AVG(r.score) AS score
                    FROM results r JOIN users u ON u.id=r.user_id
                    WHERE r.submitted_at>=? AND u.role='student' AND u.banned=0
                    GROUP BY u.id, u.name, u.class_name HAVING SUM(r.xp)>0
                    ORDER BY SUM(r.xp) DESC, AVG(r.score) DESC, u.name""", period_start(period))
    if class_name:
        board = [b for b in board if class_name in split_classes(b["class_name"])]
    for n, row in enumerate(board, 1):
        row.update(rank=n, xp=int(row["xp"]), score=round(float(row["score"])))
    return board


# ------------------------------------------------------------------ staff rules
def can_edit(user, quiz):
    return bool(quiz) and (user["role"] == "admin" or (user["role"] == "teacher" and quiz["created_by"] == user["id"]))


def staff_quizzes(user):
    sql = """SELECT q.*, c.title AS category, c.icon, COALESCE(c.classes,'') AS cat_classes, COALESCE(c.students,'') AS cat_students, (SELECT COUNT(*) FROM questions x WHERE x.quiz_id=q.id) AS bank,
             (SELECT COUNT(*) FROM results r WHERE r.quiz_id=q.id) AS plays
             FROM quizzes q LEFT JOIN categories c ON c.id=q.category_id"""
    if user["role"] == "admin":
        return rows(sql + " ORDER BY q.created_at DESC")
    return rows(sql + " WHERE q.created_by=? ORDER BY q.created_at DESC", user["id"])


def bank_size(quiz_id):
    return one("SELECT COUNT(*) AS n FROM questions WHERE quiz_id=?", quiz_id)["n"]


def unpublish_if_short(quiz_id):
    """A live quiz must keep enough questions. Returns True when it was moved to draft."""
    quiz = one("SELECT * FROM quizzes WHERE id=?", quiz_id)
    if quiz and quiz["status"] == "published" and bank_size(quiz_id) < max(1, quiz["question_count"]):
        execute("UPDATE quizzes SET status='draft' WHERE id=?", quiz_id)
        return True
    return False


def clean_question(text, options, answer, explanation):
    """Needs 2 to 5 options. Returns (question tuple, error)."""
    text, options = str(text).strip(), [str(o).strip() for o in options]
    while options and not options[-1]:
        options.pop()
    if not text:
        return None, "question is empty"
    if len(options) < 2:
        return None, "at least 2 options are needed"
    if not all(options):
        return None, "an option in the middle is empty"
    if len(set(options)) < len(options):
        return None, "two options are the same"
    letter = str(answer).strip().upper()
    if not letter or letter not in LETTERS[:len(options)]:
        return None, "choose the correct option"
    return (text, options, LETTERS.index(letter), str(explanation).strip()), None


def saved_classes():
    """The school's own list. The built-in list is used until the admin changes it."""
    row = one("SELECT v FROM settings WHERE k='classes'")
    return json.loads(row["v"]) if row else list(CLASSES)


def save_classes(names):
    execute("INSERT INTO settings(k, v) VALUES('classes', ?) ON CONFLICT(k) DO UPDATE SET v=excluded.v", json.dumps(names))


def clean_class(name):
    return " ".join(str(name or "").replace(CLASS_SEP.strip(), " ").split())[:60]


def tidy_classes(names, known=None):
    """Clean typed class names, and use the spelling that exists already ('class 9' -> 'Class 9')."""
    known = {c.casefold(): c for c in (known or class_names())}
    names = [clean_class(n) for n in names]
    return list(dict.fromkeys(known.get(n.casefold(), n) for n in names if n))


def remember_classes(names):
    """Put new class names in the list, so everybody can choose them."""
    have = saved_classes()
    new = [n for n in names if n and n.casefold() not in {c.casefold() for c in have}]
    if new:
        save_classes(have + new)


def class_names(extra=()):
    used = [c for x in rows("SELECT DISTINCT class_name FROM users WHERE class_name<>'' ORDER BY class_name")
            for c in split_classes(x["class_name"])]
    return list(dict.fromkeys(saved_classes() + used + list(extra)))


def class_counts():
    """{class: number of students}. A student of two classes counts in both; '' holds students without a class."""
    out = {}
    for x in rows("SELECT class_name, COUNT(*) AS n FROM users WHERE role='student' GROUP BY class_name ORDER BY class_name"):
        for c in split_classes(x["class_name"]) or [""]:
            out[c] = out.get(c, 0) + x["n"]
    return out


def replace_class(run, old, new, only_students=False, keep=False):
    """Change one class of everybody who is in it, and leave their other classes. Returns the number of people."""
    sql, moved = " AND role='student'" if only_students else "", 0
    for (text,) in run("SELECT DISTINCT class_name FROM users WHERE 1=1" + sql).fetchall():
        names = split_classes(text)
        if old in names or (not old and not names):
            names = [n for c in names for n in ([c, new] if c == old and keep else [new] if c == old else [c])] or [new]
            if join_classes(names) != text:  # people who are in both classes already are not counted
                moved += run("UPDATE users SET class_name=? WHERE class_name=?" + sql, join_classes(names), text).rowcount
    return moved


def copy_paper(user, quiz_id):
    """A new draft with the same settings and questions."""
    quiz = one("SELECT * FROM quizzes WHERE id=?", quiz_id)
    if not can_edit(user, quiz):
        return
    new = {**quiz, "id": new_id(), "title": quiz["title"][:93] + " (copy)", "status": "draft", "opens": 0, "closes": 0,
           "created_by": user["id"], "created_at": now()}
    with tx() as run:
        run(f"INSERT INTO quizzes({', '.join(new)}) VALUES({','.join('?' * len(new))})", *new.values())
        for q in dicts(run("SELECT question, options, correct, explanation, pos, image FROM questions WHERE quiz_id=?", quiz_id)):
            run("INSERT INTO questions(id, quiz_id, question, options, correct, explanation, pos, image) VALUES(?,?,?,?,?,?,?,?)",
                new_id(), new["id"], *q.values())
    flash("Paper copied. The copy is a draft, so you can change it before you publish it.")
    to("papers", edit_quiz=new["id"])


def insert_many(run, table, columns, lines, size=50):
    """Many rows in few statements, because each trip to the server takes time."""
    for i in range(0, len(lines), size):
        part = lines[i:i + size]
        run(f"INSERT INTO {table}({', '.join(columns)}) VALUES " + ",".join([f"({','.join('?' * len(columns))})"] * len(part)),
            *(v for line in part for v in line))


def insert_questions(run, quiz_id, items):
    """`items` are (text, options, correct, explanation) with an optional picture at the end."""
    base = time.time_ns() // 1000
    insert_many(run, "questions", ["id", "quiz_id", "question", "options", "correct", "explanation", "image", "pos"],
                [(new_id(), quiz_id, text, json.dumps(options), correct, why, image[0] if image else "", base + i)
                 for i, (text, options, correct, why, *image) in enumerate(items)])


def add_questions(quiz_id, items):
    with tx() as run:
        insert_questions(run, quiz_id, items)


# ---- question bank
BANK_COLUMNS = ["id", "category_id", "chapter", "difficulty", "class_name", "question", "options", "correct", "explanation", "image",
                "print", "owner", "created_at"]


def fingerprint(text, options, image=""):
    """The same for two copies of a question, also with other spaces, capitals or option order."""
    def flat(x):
        return " ".join(str(x).split()).casefold()
    return sha(json.dumps([flat(text), sorted(map(flat, options)), image]))


def add_to_bank(lines):
    """`lines` are dicts with the bank columns except id, print and created_at. Returns (added, already there)."""
    with tx() as run:
        have = {x[0] for x in run("SELECT print FROM bank").fetchall()}
        new = []
        for x in lines:
            mark = fingerprint(x["question"], json.loads(x["options"]), x["image"])
            if mark not in have:
                have.add(mark)
                new.append({**x, "id": new_id(), "print": mark, "created_at": now()})
        insert_many(run, "bank", BANK_COLUMNS, [[x[c] for c in BANK_COLUMNS] for x in new])
    return len(new), len(lines) - len(new)


def bank_lines(items, owner, category_id, chapter="", difficulty="Easy", class_name=""):
    return [{"category_id": category_id, "chapter": chapter, "difficulty": difficulty, "class_name": class_name, "question": text,
             "options": json.dumps(options), "correct": correct, "explanation": why, "image": image[0] if image else "", "owner": owner}
            for text, options, correct, why, *image in items]


def papers_to_bank(user, quiz_id="", chapter=""):
    """Copy the questions of one paper, or of all papers this person may edit."""
    papers = {q["id"]: q for q in staff_quizzes(user) if quiz_id in ("", q["id"])}
    lines = []
    for x in rows("SELECT * FROM questions WHERE ?='' OR quiz_id=? ORDER BY pos, id", quiz_id, quiz_id):
        q = papers.get(x["quiz_id"])
        if q:
            classes = json.loads(q["classes"] or "[]")
            lines += bank_lines([(x["question"], json.loads(x["options"]), x["correct"], x["explanation"], x["image"])],
                                user["id"] if q["created_by"] == "system" else q["created_by"], q["category_id"], chapter,
                                q["difficulty"], classes[0] if len(classes) == 1 else "")
    flash(bank_message(*add_to_bank(lines)))


def bank_message(added, double):
    return f"{count(added, 'question')} saved in the bank." + (f" {double} {'was' if double == 1 else 'were'} there already." if double else "")


def bank_chapters(category_id=""):
    return [x["chapter"] for x in rows("SELECT DISTINCT chapter FROM bank WHERE chapter<>'' AND (?='' OR category_id=?) ORDER BY chapter",
                                       category_id, category_id)]


def tidy_chapter(name):
    name = " ".join(str(name or "").split())[:80]
    return next((c for c in bank_chapters() if c.casefold() == name.casefold()), name)


COLUMNS = ["question", "option_a", "option_b", "option_c", "option_d", "option_e", "correct", "explanation"]
HEADS = {"question": ["question", "questions", "questiontext", "mcq", "mcqs", "statement"],
         "correct": ["correct", "answer", "ans", "correctanswer", "correctoption", "rightanswer", "key"],
         "explanation": ["explanation", "reason", "detail"],
         **{f"option_{x}": [x, f"option{x}", f"option{n}", f"choice{x}", f"choice{n}", f"opt{x}"]
            for n, x in enumerate("abcde", 1)}}
MAX_ROWS = 500
XLSX = "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet"
OPTION = re.compile(r"(?:(?<=\s)|^)([(\[]?)([A-Ea-e])\s?([).\]:])\s*", re.M)
NUMBER = re.compile(r"^(?:(?:Q|Que|Question|MCQ)\s*[.#:]?\s*(?:No\.?\s*)?(\d{1,3})\s*[.):\-]*\s*|"
                    r"\(?(\d{1,3})\s*[.):\-](?:\s+|(?=[^\d\s])))(.*)$", re.I)
ANSWER = re.compile(r"^(?:the\s+)?(?:correct\s+|right\s+)?(?:answer|ans|option)\b\s*(?:is\b)?\s*[:.\-=]*\s*(.+)$", re.I)
WHY = re.compile(r"^(?:explanation|reason)\s*[:.\-]+\s*(.*)$", re.I)
KEY_HEAD = re.compile(r"^(?:the\s+)?(?:answers?\s*(?:key|sheet)|answers|key|correct answers)\s*[:.\-]*\s*", re.I)
KEY_PAIR = re.compile(r"(\d{1,3})\s*[.):\-=]*\s*[(\[]?([A-Ea-e])(?![A-Za-z])[)\].]?")
TICKS = re.compile(r"\s*(?:\*+|✓|✔|✅|\(correct\))\s*", re.I)


def letter_of(value, options):
    """'B', '(b)', 'Option B', 'B) Paris' or the option's own text -> 'B'. Unknown -> ''."""
    value = str(value).strip()
    for n, option in enumerate(options):
        if len(value) > 1 and value.casefold().rstrip(".") == str(option).strip().casefold().rstrip("."):
            return LETTERS[n]
    m = re.match(r"^(?:option\s*)?[(\[]?([A-Ea-e])(?:[)\].:]|\s*$|\s+-)", value, re.I)
    return m[1].upper() if m else ""


def split_options(text):
    """'Question a) .. b) .. c) .. d) ..' -> (question, [2 to 5 options]) or None."""
    marks = [(m.start(), m.end(), m[2].upper(), (m[1], m[2].isupper(), m[3]),
              not text[:m.start()].rpartition("\n")[2].strip()) for m in OPTION.finditer(text)]
    styles = list(dict.fromkeys(m[3] for m in marks))
    # markers of one style at line starts are the safest sign, so they are tried first
    tries = [[m for m in marks if m[3] == s and m[4]] for s in styles] + [[m for m in marks if m[3] == s] for s in styles]
    best = None
    for group in tries + [[m for m in marks if m[4]], marks]:
        for i in range(len(group) - 1, -1, -1):
            if group[i][2] != "A":
                continue
            found = [group[i]]
            for m in group[i + 1:]:
                if len(found) < 5 and m[2] == LETTERS[len(found)]:
                    found.append(m)
            if len(found) > (len(best) if best else 1):
                best = found
        if best and len(best) >= 4:
            break
    if not best:
        return None
    ends = [m[0] for m in best[1:]] + [len(text)]
    return text[:best[0][0]].strip(), [" ".join(text[m[1]:e].split()) for m, e in zip(best, ends)]


def parse_paper(text):
    """Turn the plain text of an MCQ paper into table rows. Anything unclear is left blank to fill in."""
    text = text.replace("\r", "").replace("\u00a0", " ").replace("\t", "  ")
    # "d) Rome  Ans: B" -> put the answer on its own line
    text = re.sub(r"(?i)(?<=\S)(?<!correct)(?<!right)(?<!\bthe)[ (\[]+(?=(?:correct\s+)?(?:answer|ans)\s*[:.=\-]+\s*\S)", "\n", text)
    text = re.sub(r"(?m)^(\s*[A-E])\s?[-–]\s*(?=\S)", r"\1) ", text)  # "A- Lahore"
    text = re.sub(r"(?m)^(\s*[(\[]?)([ابجدہ])(\s?[).\]:])", lambda m: m[1] + "abcde"["ابجدہ".index(m[2])] + m[3], text)
    text = re.sub(r"(?m)^\s*(?:درست\s+)?جواب\s*[:.\-=]*\s*[(\[]?([ابجدہ])[)\].]?\s*$",
                  lambda m: "Answer: " + "ABCDE"["ابجدہ".index(m[1])], text)
    lines = [ln.strip() for ln in text.split("\n")]
    numbered = sum(bool(NUMBER.match(ln)) for ln in lines) >= 2
    items, key, cur, blank, in_key = [], [], None, True, False

    def start(n, first):
        items.append({"n": n, "text": first, "ans": "", "why": None})
        return items[-1]

    for ln in lines:
        if not ln:
            blank = True
            continue
        was_blank, blank = blank, False
        head = KEY_HEAD.match(ln)
        rest = ln[head.end():] if head else ln
        pairs = KEY_PAIR.findall(rest)
        only_pairs = bool(pairs) and not KEY_PAIR.sub("", rest).strip(" ,;|/")
        if items and ((head and (not rest or only_pairs)) or (only_pairs and (in_key or len(pairs) > 1))):
            key += pairs
            in_key = True
            continue
        in_key = False
        done = bool(cur) and split_options(cur["text"]) is not None
        num = NUMBER.match(ln)
        if num and numbered:
            n = int(num[1] or num[2])
            if cur is None or n == cur["n"] + 1 or (done and (n > cur["n"] or n == 1)):
                cur = start(n, num[3])
                continue
        if cur and (why := WHY.match(ln)):
            cur["why"] = why[1]
            continue
        if cur and done and (ans := ANSWER.match(ln)):
            cur["ans"] = ans[1].strip(" )]")
            continue
        if not numbered and not OPTION.match(ln):
            if cur is None or (done and (was_blank or (cur["ans"] and cur["why"] is None))):
                cur = start(len(items) + 1, ln)
                continue
            if was_blank and not done:  # a title above the first question
                cur["text"] = ln
                continue
        if cur is None:
            continue
        if cur["why"] is not None:
            if not was_blank:
                cur["why"] += " " + ln
        elif not (done and was_blank and not OPTION.match(ln)):
            cur["text"] += "\n" + ln

    out = []
    for item in items[:MAX_ROWS]:
        question, options = split_options(item["text"]) or (item["text"], [])
        ticked = [n for n, o in enumerate(options) if re.search(r"^\s*(\*|✓|✔|✅)|(\*|✓|✔|✅|\(correct\))\s*$", o, re.I)]
        if len(ticked) == 1:
            options[ticked[0]] = TICKS.sub(" ", options[ticked[0]]).strip()
        answer = letter_of(item["ans"], options) or (LETTERS[ticked[0]] if len(ticked) == 1 else "")
        options += [""] * (5 - len(options))
        out.append([item["n"], [question, *options, answer, (item["why"] or "").strip()]])
    for n, letter in key:
        for row in out:
            if row[0] == int(n) and not row[1][6]:
                row[1][6] = letter.upper()
                break
    return [row for _, row in out]


def table_rows(table):
    """Rows of a sheet or Word table whose first row has headings. None if the headings are not known."""
    if not table:
        return None
    heads = [re.sub(r"[^a-z0-9]", "", str(h).lower()) for h in table[0]]
    where = {col: next((i for i, h in enumerate(heads) if h in names), None) for col, names in HEADS.items()}
    if any(where[c] is None for c in COLUMNS[:3]):
        return None
    out = []
    for line in table[1:]:
        row = [str(line[where[c]]).strip() if where[c] is not None and where[c] < len(line) else "" for c in COLUMNS]
        if any(row):
            row[6] = letter_of(row[6], row[1:6])
            out.append(row)
    return out[:MAX_ROWS]


W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"


def read_docx(data):
    """Returns (text, tables). Automatic 1. 2. and a) b) numbering is written out as text."""
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        if sum(f.file_size for f in z.infolist() if f.filename.endswith(".xml")) > 60_000_000:
            raise ValueError("too big")
        body = ElementTree.fromstring(z.read("word/document.xml"))
        parts = {n: ElementTree.fromstring(z.read(f"word/{n}.xml")) for n in ("numbering", "styles")
                 if f"word/{n}.xml" in z.namelist()}
    formats, lists, styles = {}, {}, {}
    if "numbering" in parts:
        for a in parts["numbering"].iter(W + "abstractNum"):
            for lvl in a.iter(W + "lvl"):
                fmt = lvl.find(W + "numFmt")
                formats[a.get(W + "abstractNumId"), lvl.get(W + "ilvl")] = fmt.get(W + "val") if fmt is not None else ""
        for num in parts["numbering"].iter(W + "num"):
            lists[num.get(W + "numId")] = num.find(W + "abstractNumId").get(W + "val")
    if "styles" in parts:
        for s in parts["styles"].iter(W + "style"):
            if s.find(f"{W}pPr/{W}numPr") is not None:
                styles[s.get(W + "styleId")] = s.find(f"{W}pPr/{W}numPr")
    counts = {}

    def label(p):
        num = p.find(f"{W}pPr/{W}numPr")
        if num is None:
            style = p.find(f"{W}pPr/{W}pStyle")
            num = styles.get(style.get(W + "val")) if style is not None else None
        if num is None or num.find(W + "numId") is None:
            return ""
        num_id = num.find(W + "numId").get(W + "val")
        level = num.find(W + "ilvl").get(W + "val") if num.find(W + "ilvl") is not None else "0"
        for old in [k for k in counts if k[0] == num_id and int(k[1]) > int(level)]:
            del counts[old]
        n = counts[num_id, level] = counts.get((num_id, level), 0) + 1
        fmt = formats.get((lists.get(num_id), level), "")
        return f"{n}. " if fmt.startswith("decimal") else f"{'abcde'[(n - 1) % 5]}) " if "Letter" in fmt else ""

    def words(p):
        text = "".join("\n" if e.tag in (W + "br", W + "cr") else "  " if e.tag == W + "tab" else e.text or ""
                       if e.tag.endswith("}t") else "" for e in p.iter())
        return label(p) + text if text.strip() else ""

    lines, tables = [], []

    def walk(node):
        for child in node:
            if child.tag == W + "p":
                lines.append(words(child))
            elif child.tag == W + "tbl":
                table = [["\n".join(filter(None, (words(p) for p in cell.iter(W + "p")))) for cell in tr.findall(W + "tc")]
                         for tr in child.iter(W + "tr")]
                tables.append(table)
                if table_rows(table) is None:
                    lines.extend("  ".join(row) for row in table)
            else:
                walk(child)
    walk(body)
    return "\n".join(lines), tables


def read_paper(name, data):
    """Read an uploaded MCQ paper. Returns (table rows, error)."""
    kind = name.lower().rpartition(".")[2]
    try:
        if kind in ("xlsx", "csv"):
            if kind == "xlsx":
                df = pd.read_excel(io.BytesIO(data), dtype=str, keep_default_na=False, header=None)
            else:
                df = pd.read_csv(io.StringIO(plain_text(data)), dtype=str, keep_default_na=False, header=None)
            found = table_rows(df.fillna("").astype(str).values.tolist())
            if found is None:
                return [], "The first row must have these headings: " + ", ".join(COLUMNS) + ". Please use the template."
        elif kind == "docx":
            text, tables = read_docx(data)
            found = [row for t in tables for row in table_rows(t) or []] + parse_paper(text)
        elif kind == "pdf":
            from pypdf import PdfReader
            text = "\n".join(page.extract_text() or "" for page in PdfReader(io.BytesIO(data)).pages[:200])
            if len(text.strip()) < 20:
                return [], ("This PDF has only pictures of pages, so the text cannot be read. "
                            "Please upload a Word file or paste the text.")
            found = parse_paper(text)
        else:
            found = parse_paper(plain_text(data))
    except Exception as error:
        print("Qwizly could not read a paper:", type(error).__name__, error)
        return [], "This file could not be read. Try saving it again as .docx, or paste the text."
    if len(found) >= MAX_ROWS:
        return [], f"This file has {MAX_ROWS} questions or more. Please split it into smaller files."
    return (found, None) if found else ([], "No MCQs were found. Please check the format shown below.")


def plain_text(data):
    for encoding in ("utf-16",) if data[:2] in (b"\xff\xfe", b"\xfe\xff") else ("utf-8-sig", "cp1252"):
        try:
            return data.decode(encoding)
        except UnicodeDecodeError:
            pass
    return data.decode("utf-8", "replace")


def check_rows(table):
    """Returns (good questions, problems). Empty rows are ignored."""
    good, problems = [], []
    for n, row in enumerate(table, 1):
        row = ["" if v is None or v != v else str(v) for v in row]
        if not any(v.strip() for v in row):
            continue
        item, error = clean_question(row[0], row[1:6], row[6], row[7])
        good.append(item) if item else problems.append(f"Row {n}: {error}")
    return good, problems


def safe_cells(df):
    """Text that looks like a formula is made harmless."""
    df = df.map(lambda v: re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", v) if isinstance(v, str) else v)  # Excel refuses these
    return df.map(lambda v: "'" + v if isinstance(v, str) and v[:1] in ("=", "+", "-", "@") else v)


def xlsx_bytes(sheets):
    """{sheet name: list of rows} -> Excel file."""
    out = io.BytesIO()
    with pd.ExcelWriter(out, engine="openpyxl") as book:
        for name, data in sheets.items():
            safe_cells(pd.DataFrame(data or [{"Info": "No data yet"}])).to_excel(book, index=False, sheet_name=name[:31])
            sheet = book.sheets[name[:31]]
            for column in sheet.columns:
                sheet.column_dimensions[column[0].column_letter].width = min(
                    45, 3 + max(len(str(c.value)) if c.value is not None else 0 for c in column))
            sheet.freeze_panes = "A2"
    return out.getvalue()


# ------------------------------------------------------------------ look and feel
def drawing(svg, alt=""):
    """st.html removes <svg> tags, so every drawing is shown as an image."""
    size = "".join(f' {k}="{v}"' for k, v in re.findall(r'\b(width|height)="(\d+)"', svg.split(">")[0]))
    data = base64.b64encode(svg.replace("<svg ", '<svg xmlns="http://www.w3.org/2000/svg" ', 1).encode()).decode()
    return f'<img src="data:image/svg+xml;base64,{data}" alt="{alt}"{size}>'


LOGO = """<svg viewBox="0 0 100 100" width="{s}" height="{s}" role="img" aria-label="Qwizly logo">
<defs><linearGradient id="g{s}" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#4F46E5"/>
<stop offset="1" stop-color="#7C3AED"/></linearGradient></defs>
<rect width="100" height="100" rx="24" fill="url(#g{s})" stroke="#ffffff" stroke-opacity=".35" stroke-width="1.5"/>
<circle cx="46" cy="45" r="25" fill="none" stroke="#fff" stroke-width="10"/>
<path d="M64 63 L80 79" stroke="#fff" stroke-width="12" stroke-linecap="round"/>
<path d="M35 45 L44 54 L59 36" fill="none" stroke="#FF8A00" stroke-width="8" stroke-linecap="round" stroke-linejoin="round"/>
</svg>"""


def logo(size):
    return drawing(LOGO.format(s=size), "Qwizly logo")


TROPHY = drawing("""<svg viewBox="0 0 64 64" width="72" height="72" aria-hidden="true"><path d="M20 10h24v16a12 12 0 0 1-24 0z" fill="#F97316"/>
<path d="M20 14h-9c0 10 4 15 10 16M44 14h9c0 10-4 15-10 16" fill="none" stroke="#F97316" stroke-width="4" stroke-linecap="round"/>
<path d="M32 38v9" stroke="#4F46E5" stroke-width="5"/><path d="M20 54h24" stroke="#4F46E5" stroke-width="7" stroke-linecap="round"/></svg>""")
CROWN = drawing("""<svg viewBox="0 0 32 22" width="30" height="21" role="img" aria-label="First place"><path d="M2 5l7 6 7-10 7 10 7-6-3 15H5z" fill="#F97316"/></svg>""", "First place")

# Ink #1B1B3A, muted #5B5D78, rule #DCDDEA, desk #F6F7FB, indigo #4F46E5, orange #F97316 for the one main action.
# Answer options and question numbers look like the bubbles of a printed answer sheet.
CSS = """<style>
@import url('https://fonts.googleapis.com/css2?family=Nunito:wght@400;600;700;800&family=Poppins:wght@500;600;700&family=Noto+Naskh+Arabic:wght@500;700&display=swap');
:root{color-scheme:light}
.stApp{background:#F6F7FB;color:#1B1B3A}
.stApp,.stApp p,.stApp label,.stApp button,.stApp input,.stApp textarea{font-family:'Nunito','Segoe UI',sans-serif}
.stApp h1,.stApp h2,.stApp h3,.stApp h4,.q-top,.q-big,.q-kpis b,.q-stat b,.q-time,.q-ring div,.q-step
 {font-family:'Poppins','Nunito',sans-serif;letter-spacing:-.01em}
.stApp p,.stApp label,.stApp h1,.stApp h2,.stApp h3,.stApp h4{color:#1B1B3A}
.stApp h2{font-size:1.6rem;font-weight:600;padding:0}.stApp h3{font-size:1.15rem;font-weight:600;padding:.9rem 0 .55rem}
[class*="st-key-card_"] h3{padding-top:.1rem}
header[data-testid="stHeader"]{background:transparent}
[data-testid="stMainBlockContainer"]{max-width:__WIDTH__px;padding:2.6rem 1rem 8rem;margin:0 auto}
.stApp button{border-radius:8px;min-height:44px}.stApp button p{font-weight:700}
.stApp button[kind="primary"],.stApp button[kind="primaryFormSubmit"]{background:#4F46E5;border-color:#4F46E5;color:#fff}
.stApp button[kind="primary"] p,.stApp button[kind="primaryFormSubmit"] p{color:#fff}
.stApp button[kind="secondary"],.stApp button[kind="secondaryFormSubmit"]{background:#fff;border-color:#C9CBDD;color:#1B1B3A}
.stApp button[kind="secondary"]:hover{border-color:#4F46E5;background:#F5F5FF}
.stApp button:focus-visible{outline:3px solid #A5B4FC;outline-offset:2px}
.stApp button:disabled{opacity:.45}
.stApp [class*="st-key-cta_"] button{background:#F97316;border-color:#F97316;color:#1B1B3A}
.stApp [class*="st-key-cta_"] button p{color:#1B1B3A}
.stApp [class*="st-key-cta_"] button:hover{background:#EA6A0C;border-color:#EA6A0C}
[class*="st-key-opt_"] button{justify-content:flex-start;text-align:left;padding:10px 14px;min-height:54px}
[class*="st-key-opt_"] button>div{justify-content:flex-start;width:100%}
[class*="st-key-opt_"] button p{text-align:left;font-size:1.02rem;font-weight:600}
[class*="st-key-opt_"] button p strong{display:inline-grid;place-items:center;width:30px;height:30px;border-radius:50%;
 border:2px solid #4F46E5;color:#4F46E5;font-size:.86rem;margin-right:12px;vertical-align:middle}
[class*="st-key-opt_"] button[kind="primary"] p strong{background:#fff;border-color:#fff}
[class*="st-key-card_"],.stApp [data-testid="stForm"]{background:#fff;border-radius:12px;border-color:#DCDDEA}
[class*="st-key-row_"] [data-testid="stHorizontalBlock"]{flex-wrap:nowrap;gap:.6rem;align-items:center}
[class*="st-key-row_"] [data-testid="stColumn"]{min-width:0;flex:1 1 0;width:auto}
.st-key-row_head [data-testid="stColumn"]:first-child{flex:1 1 auto}
.st-key-row_head [data-testid="stColumn"]:last-child{flex:0 0 auto}
.st-key-row_nav{position:fixed;left:0;right:0;bottom:0;z-index:99;background:#fff;border-top:1px solid #DCDDEA;
 padding:6px max(10px,calc(50vw - 340px)) 8px;width:100%}
.stApp .st-key-row_nav button{padding:4px 2px;border-color:transparent;background:transparent;color:#5B5D78}
.stApp .st-key-row_nav button p{font-size:.8rem;color:inherit;text-align:center}
.stApp .st-key-row_nav button[kind="primary"]{color:#4F46E5;background:#EEF0FF}
.stApp .st-key-nav_admin{border-bottom:1px solid #DCDDEA}
.st-key-nav_admin [data-testid="stHorizontalBlock"]{gap:0;flex-wrap:wrap}
.st-key-nav_admin [data-testid="stColumn"]{width:auto;min-width:0;flex:0 0 auto}
.stApp .st-key-nav_admin button{background:transparent;border:0;border-bottom:3px solid transparent;border-radius:0;padding:4px 12px;color:#5B5D78}
.stApp .st-key-nav_admin button p{color:inherit;font-size:.92rem;white-space:nowrap}
.stApp .st-key-nav_admin button{padding:4px 9px}
.stApp .st-key-nav_admin button[kind="primary"]{border-bottom-color:#4F46E5;color:#4F46E5}
.stApp .st-key-nav_admin button:hover{color:#4F46E5}
@media(max-width:640px){.st-key-row_nav{padding-bottom:44px}.stApp .st-key-row_nav button p{font-size:.7rem}
 .st-key-row_head .q-school{display:none}[data-testid="stMainBlockContainer"]{padding-bottom:10rem}.stApp .st-key-nav_admin button{padding:2px 9px;min-height:40px}}
[class*="st-key-tabs_"] [data-testid="stHorizontalBlock"]{display:grid;gap:.6rem;
 grid-template-columns:repeat(auto-fit,minmax(122px,1fr))}
[class*="st-key-tabs_"] [data-testid="stColumn"],[class*="st-key-nums_"] [data-testid="stColumn"]{width:auto;min-width:0;flex:none}
[class*="st-key-nums_"] [data-testid="stHorizontalBlock"]{display:grid;gap:.7rem;padding:4px;
 grid-template-columns:repeat(auto-fill,minmax(42px,1fr));justify-items:center}
.stApp [class*="st-key-nums_"] button{padding:0;width:40px;min-width:40px;height:40px;min-height:40px;border-radius:50%;border-width:2px;border-color:#4F46E5}
.q-page{display:flex;justify-content:space-between;align-items:flex-end;gap:8px 24px;flex-wrap:wrap;margin-top:6px}
.q-page h2{margin:0}.q-page p{margin:4px 0 0;color:#5B5D78}.q-page .q-ur{color:#5B5D78;font-size:1.05rem}
.q-poster{background:#312E81;border-radius:12px;padding:32px 28px 28px;color:#fff}
.stApp .q-poster h1{color:#fff;font-size:2rem;font-weight:600;line-height:1.2;margin:0;padding:0}.stApp .q-poster p{color:#D5D7F7;margin:8px 0 22px}
.q-people{display:grid;grid-template-columns:repeat(3,1fr);gap:12px}.q-people figure,.q-crew figure{margin:0;overflow:hidden}
.q-people img{display:block;width:100%;aspect-ratio:4/5;object-fit:cover;border-radius:8px}
.q-people figcaption{text-align:center;font-weight:700;font-size:.9rem;padding-top:6px}
.q-people img{background:#E4E7FF}.q-two-up{grid-template-columns:repeat(2,1fr)}
.q-small{grid-template-columns:repeat(6,1fr)}.q-small.q-one{grid-template-columns:minmax(0,360px)}
.q-people.q-one:not(.q-small){grid-template-columns:1fr}
.q-people.q-one img{aspect-ratio:auto;height:auto;max-height:520px;object-position:50% 0;background:none}
.q-banner{display:flex;justify-content:space-between;align-items:flex-end;gap:12px;background:#E4E7FF;border-radius:12px;overflow:hidden;min-height:112px}
.q-banner>div:first-child{padding:18px 0 18px 20px;align-self:center;min-width:0}.q-banner h2{margin:0}.q-banner p{margin:4px 0 0;color:#44465E}
.q-banner .q-tag{margin:8px 0 0}.q-crew{display:flex;align-self:stretch;flex:none}.q-crew figcaption{display:none}
.q-crew figure{width:86px}.q-crew.q-one figure{width:210px}.q-crew.q-one img{object-position:50% 0}.q-crew img{display:block;width:100%;height:100%;min-height:112px;max-height:150px;object-fit:cover}
@media(max-width:640px){.q-poster{padding:18px 16px 16px}.stApp .q-poster h1{font-size:1.3rem}.stApp .q-poster p{margin:4px 0 12px;font-size:.9rem}
 .q-poster .q-people{grid-template-columns:repeat(6,1fr);gap:5px}.q-poster .q-people figcaption{display:none}.q-poster .q-people img{border-radius:5px}
 .q-poster .q-people.q-one{grid-template-columns:1fr}.q-poster .q-people.q-one img{max-height:190px}
 .q-crew figure{width:64px}.q-crew.q-one figure{width:130px}.q-crew figure:nth-child(3){display:none}}
.q-top{display:flex;align-items:center;gap:10px;font-size:1.15rem;font-weight:600;color:#1B1B3A;min-width:0}
.q-top>div span{font-family:'Nunito',sans-serif;font-size:.8rem;font-weight:700;color:#4F46E5;margin-left:8px}
.q-school{display:flex;align-items:center;justify-content:center;gap:8px;font-weight:700;color:#5B5D78;font-size:.95rem;overflow-wrap:anywhere}
.q-school img{height:30px;max-width:64px;object-fit:contain}.q-top .q-school{border-left:1px solid #DCDDEA;padding-left:12px;font-size:.88rem}
.q-stats,.q-kpis{display:grid;background:#fff;border:1px solid #DCDDEA;border-radius:12px;overflow:hidden;gap:1px}
.q-stats{grid-template-columns:repeat(auto-fit,minmax(58px,1fr))}.q-kpis{grid-template-columns:repeat(auto-fit,minmax(150px,1fr))}
.q-stat{padding:12px 6px;text-align:center;box-shadow:0 0 0 1px #DCDDEA}
.q-stat b{display:block;font-size:1.2rem;font-weight:600;font-variant-numeric:tabular-nums}.q-stat span{font-size:.8rem;color:#5B5D78}
.q-kpis>div{padding:16px 20px;box-shadow:0 0 0 1px #DCDDEA}
.q-kpis span{color:#5B5D78;font-size:.9rem}.q-kpis b{display:block;font-size:1.75rem;font-weight:600;line-height:1.35;font-variant-numeric:tabular-nums}
.q-tile{text-align:center;font-size:1.7rem;line-height:1.4}.q-tile img{width:40px;height:40px;object-fit:contain}
.q-name{font-weight:700;font-size:1.05rem;overflow-wrap:anywhere}.q-meta{color:#5B5D78;font-size:.9rem}
.q-facts{display:inline-flex;flex-wrap:wrap;gap:2px 16px}.q-mid .q-facts{justify-content:center}
.q-tag{display:inline-block;border-radius:6px;padding:1px 8px;font-family:'Nunito',sans-serif;font-size:.78rem;font-weight:700;margin-left:8px;
 letter-spacing:0;vertical-align:middle}
.q-Easy,.q-A{background:#DCFCE7;color:#166534}.q-Medium{background:#FFEDD5;color:#9A3412}.q-Hard,.q-D,.q-F{background:#FEE2E2;color:#991B1B}
.q-B,.q-C{background:#E0E7FF;color:#3730A3}.q-off{background:#E8E9F1;color:#44465E}
.q-bar{height:6px;background:#E3E5F0;border-radius:3px;overflow:hidden}.q-bar i{display:block;height:100%;background:#4F46E5}
.q-line{display:flex;justify-content:space-between;align-items:center;font-weight:700;margin-bottom:4px}
.q-time{font-size:1.3rem;font-weight:600;font-variant-numeric:tabular-nums}.q-low{color:#B91C1C}
.q-ask{background:#fff;border:1px solid #DCDDEA;border-radius:12px;padding:20px;font-size:1.15rem;
 font-weight:700;line-height:1.5;white-space:pre-wrap;overflow-wrap:anywhere}
.q-ring{width:140px;height:140px;border-radius:50%;margin:14px auto;display:grid;place-items:center}
.q-ring div{width:116px;height:116px;border-radius:50%;background:#F6F7FB;display:grid;place-items:center;font-size:1.7rem;font-weight:600}
.q-mid{text-align:center}.q-big{font-size:1.55rem;font-weight:600;margin-top:6px}
.q-badge{display:inline-block;background:#FFEDD5;color:#9A3412;border-radius:6px;padding:5px 14px;font-weight:700;margin-top:8px}
.q-rev{background:#fff;border:1px solid #DCDDEA;border-radius:12px;padding:16px;margin-bottom:10px;overflow-wrap:anywhere}
.q-opt{border-radius:6px;padding:7px 12px;margin-top:6px;border:1px solid #E3E5F0}
.q-good{background:#DCFCE7;border-color:#22C55E;color:#14532D}.q-bad{background:#FEE2E2;border-color:#EF4444;color:#7F1D1D}
.q-pod{display:flex;align-items:flex-end;gap:4px;justify-content:center;border-bottom:2px solid #4F46E5}
.q-pod>div{flex:1;max-width:180px;text-align:center;font-weight:700;font-size:.92rem;overflow-wrap:anywhere}
.q-crown{height:24px}.q-step{border-radius:6px 6px 0 0;display:grid;place-items:center;font-size:1.4rem;font-weight:600;margin-top:8px}
.q-av{width:40px;height:40px;border-radius:50%;background:#E0E7FF;color:#3730A3;display:inline-grid;place-items:center;font-weight:700;flex:none}
.q-av{overflow:hidden}.q-av img{width:100%;height:100%;object-fit:cover}.q-av-pod{width:58px;height:58px;font-size:1.1rem}
.q-av-big{width:104px;height:104px;font-size:2rem}
.q-status{font-size:.88rem;font-weight:400;color:#3730A3;overflow-wrap:anywhere;unicode-bidi:plaintext}.q-me .q-status{color:#fff}
.q-row{display:flex;align-items:center;gap:12px;background:#fff;border:1px solid #DCDDEA;margin-top:-1px;padding:10px 14px}
.q-row:first-child{border-radius:12px 12px 0 0}.q-row:last-child{border-radius:0 0 12px 12px}.q-row:only-child{border-radius:12px}
.q-row>div:nth-child(3){flex:1;min-width:0;overflow-wrap:anywhere}
.q-me{background:#4F46E5;border-color:#4F46E5;color:#fff}.q-me .q-meta{color:#E0E7FF}
.q-head{display:flex;gap:14px;align-items:center}.q-head>div:last-child{min-width:0}
.q-head .q-tile{background:#F1F2FA;border-radius:8px;width:52px;height:52px;display:grid;place-items:center;flex:none}
.q-two{display:grid;grid-template-columns:repeat(auto-fit,minmax(220px,1fr));gap:0 10px}
.q-ur{font-family:'Noto Naskh Arabic','Noto Nastaliq Urdu',serif;direction:rtl;unicode-bidi:isolate;display:inline-block}
.q-ask,.q-rev .q-name,.q-opt{unicode-bidi:plaintext}
.q-splash{position:fixed;inset:0;z-index:999999;background:linear-gradient(145deg,#4F46E5,#7C3AED);color:#fff;
 display:flex;flex-direction:column;align-items:center;justify-content:center;gap:14px;pointer-events:none;
 animation:qout .4s ease 2.2s forwards}
.q-parade{position:absolute;bottom:0;display:flex;justify-content:center;width:100%}.q-parade figure{margin:0;width:min(16.6%,130px)}
.q-parade img{display:block;width:100%;aspect-ratio:4/5;object-fit:cover}.q-parade figcaption{display:none}
.q-parade.q-one figure{width:min(92%,760px)}.q-parade.q-one img{aspect-ratio:auto;height:34vh;object-position:50% 0;border-radius:12px 12px 0 0}
.q-splash b{font-family:'Poppins',sans-serif;font-size:2.4rem;font-weight:600}
.q-load{width:180px;height:6px;border-radius:3px;background:#ffffff40;overflow:hidden}
.q-load i{display:block;height:100%;background:#FF8A00;animation:qload 2.1s ease forwards}
@keyframes qload{from{width:0}to{width:100%}}@keyframes qout{to{opacity:0;visibility:hidden}}
/* choices look like tabs you can press, not like small dots */
[data-testid="stRadio"] [role="radiogroup"]{gap:8px;flex-wrap:wrap}
[data-testid="stRadio"] [role="radiogroup"] label{margin:0;padding:7px 14px;border:1px solid #C9CBDD;border-radius:8px;background:#fff;cursor:pointer}
[data-testid="stRadio"] [role="radiogroup"] label>div:first-child:not(:only-child),
[data-testid="stRadio"] [role="radiogroup"] label div:has(+[data-testid="stMarkdownContainer"]){display:none}
[data-testid="stRadio"] [role="radiogroup"] label p{font-weight:700;font-size:.92rem;color:#44465E}
[data-testid="stRadio"] [role="radiogroup"] label:hover{border-color:#4F46E5}
[data-testid="stRadio"] [role="radiogroup"] label:has(input:checked){background:#EEF0FF;border-color:#4F46E5}
[data-testid="stRadio"] [role="radiogroup"] label:has(input:checked) p{color:#3730A3}
[data-testid="stRadio"] [role="radiogroup"] label:has(input:focus-visible){outline:3px solid #A5B4FC;outline-offset:2px}
.stApp [class*="st-key-card_"] [data-testid="stForm"],[data-testid="stExpander"] [data-testid="stForm"]{border:0;padding:4px 0 0;background:transparent}
.stApp [data-testid="stTooltipIcon"] button,.stApp [data-testid="stTooltipHoverTarget"] button{min-height:0}
[data-testid="stExpander"] details{overflow:hidden;background:#fff;border-color:#DCDDEA;border-radius:12px}
/* a category is one card; the button covers all of it */
[class*="st-key-tile_"]{position:relative;background:#fff;border:1px solid #DCDDEA;border-radius:12px;padding:14px 6px 8px;gap:2px;height:100%}
[class*="st-key-tile_"]:hover{border-color:#4F46E5}
[class*="st-key-tile_"] div{position:static!important}
.stApp [class*="st-key-tile_"] button{border:0;background:transparent;position:static;min-height:40px;padding:2px}
[class*="st-key-tile_"] button::after{content:"";position:absolute;inset:0;border-radius:12px}
[class*="st-key-tile_"] button p{white-space:normal;line-height:1.25;font-size:.92rem;text-align:center}
[class*="st-key-row_cats"] [data-testid="stHorizontalBlock"]{align-items:stretch}
[class*="st-key-row_cats"] [data-testid="stColumn"]>div{height:100%}
.st-key-row_tools button p{font-size:.88rem;color:#5B5D78}
.stElementContainer:has(>.st-key-away_tick),.st-key-away_tick{display:none!important}
/* pop-up windows live outside .stApp */
[data-testid="stDialog"] :is(p,li,label,button,h2){font-family:'Nunito','Segoe UI',sans-serif;color:#1B1B3A}
[data-testid="stDialog"] h2,[data-testid="stDialog"] h2 *{font-family:'Poppins','Nunito',sans-serif;font-weight:600}
[data-testid="stDialog"] [class*="st-key-"] button{border-radius:8px;min-height:44px}[data-testid="stDialog"] button p{font-weight:700}
[data-testid="stDialog"] [class*="st-key-cta_"] button{background:#F97316;border-color:#F97316}
[data-testid="stDialog"] [class*="st-key-cta_"] button:hover{background:#EA6A0C;border-color:#EA6A0C}
.q-pic{display:block;max-width:100%;max-height:340px;margin:12px 0 4px;border-radius:8px}
.q-empty{border:1px dashed #C9CBDD;border-radius:12px;padding:26px 16px;text-align:center;color:#5B5D78;font-weight:600}
.q-note{background:#fff;border:1px solid #DCDDEA;border-radius:12px;padding:14px 16px;margin-bottom:8px;unicode-bidi:plaintext}
.q-body{white-space:pre-wrap;overflow-wrap:anywhere;unicode-bidi:plaintext;margin:2px 0}
.q-panel{background:#fff;border:1px solid #DCDDEA;border-radius:12px;padding:16px 16px 6px}
.q-badges{display:grid;grid-template-columns:repeat(4,1fr);gap:8px}
.q-badges>div{background:#fff;border:1px solid #DCDDEA;border-radius:12px;padding:12px 6px;text-align:center}
.q-badges span{display:block;font-size:1.7rem;line-height:1.3}.q-badges b{display:block;font-size:.88rem}
.q-badges small{display:block;color:#5B5D78;font-size:.78rem;line-height:1.3}
.q-badges .q-locked{background:transparent}.q-badges .q-locked span{filter:grayscale(1);opacity:.4}.q-badges .q-locked b{color:#5B5D78}
@media(min-width:900px){.st-key-row_nav{top:0;bottom:auto;border-top:0;border-bottom:1px solid #DCDDEA;padding:7px calc(50vw - 340px)}
 .stApp:has(.st-key-row_nav) [data-testid="stMainBlockContainer"]{padding-top:5.4rem;padding-bottom:4rem}
 .stApp:has(.st-key-row_nav) header[data-testid="stHeader"],.stApp:has(.st-key-row_nav) header[data-testid="stHeader"] *{pointer-events:none}
 .stApp:has(.st-key-row_nav) header[data-testid="stHeader"] :is(button,a){pointer-events:auto}}
@media(max-width:640px){.q-badges{grid-template-columns:repeat(2,1fr)}
 .st-key-row_nav button p{display:flex;flex-direction:column;align-items:center;gap:1px;line-height:1.2}
 .stApp .st-key-row_nav button p span{font-size:1.35rem}
 .st-key-nav_admin [data-testid="stHorizontalBlock"]{flex-wrap:nowrap!important;overflow-x:auto;scrollbar-width:none}
 .st-key-nav_admin [data-testid="stColumn"]{flex:0 0 auto!important}}
@media(prefers-reduced-motion:reduce){.q-splash,.q-load i{animation-duration:.01s}}
</style>"""


def use_light_theme():
    """Brand colours for Streamlit's own widgets, also for people on dark mode."""
    try:
        from streamlit import config
        if config.get_option("theme.primaryColor") != "#4F46E5":
            for key, value in {"base": "light", "primaryColor": "#4F46E5", "backgroundColor": "#F6F7FB",
                               "secondaryBackgroundColor": "#FFFFFF", "showWidgetBorder": True, "textColor": "#1B1B3A",
                               "borderColor": "#C9CBDD", "baseRadius": "8px", "client.toolbarMode": "minimal"}.items():
                try:
                    config.set_option(key if "." in key else "theme." + key, value)
                except Exception:
                    pass  # an option this Streamlit version does not have
    except Exception:
        pass


def ur(text):
    return f'<span class="q-ur" lang="ur">{text}</span>'


def grade_tag(score):
    return f'<span class="q-tag q-{grade(score)[0]}">Grade {grade(score)}</span>'


def pass_tag(r):
    text = pass_text(r)
    return f'<span class="q-tag q-{"Easy" if text == "Pass" else "Hard"}">{text}</span>' if text else ""


def facts_html(items):
    return '<span class="q-facts">' + "".join(f"<span>{esc(x)}</span>" for x in items) + "</span>"


@st.cache_data(ttl=300, show_spinner=False)
def school_info(url):
    return {x["k"]: x["v"] for x in rows("SELECT k, v FROM settings WHERE k IN ('school_name','school_line','school_logo','photos','student_profiles','allow_signup','student_edit','student_reports')")}


def school_line():
    school = school_info(secret("DATABASE_URL"))
    picture = f'<img src="{esc(school["school_logo"])}" alt="">' if school.get("school_logo") else ""
    return f'<div class="q-school">{picture}{esc(school["school_name"])}</div>' if school.get("school_name") else ""


def brand_bar(role=""):
    st.html(f'<div class="q-top">{logo(36)}<div>Qwizly{f"<span>{role}</span>" if role else ""}</div>{school_line()}</div>')


# ---- kids in costumes for the login page and page headers (drawn for Qwizly, 160 x 200)
def draw_kid(skin, back, clothes, hair_back="", hair_front="", extra="", behind=""):
    dark = "#1B1B3A"
    eyes = "".join(f'<circle cx="{x}" cy="96" r="4.6" fill="{dark}"/><circle cx="{x + 1.6}" cy="94.2" r="1.6" fill="#fff"/>' for x in (67, 93))
    return (f'<svg viewBox="0 0 160 200" preserveAspectRatio="xMidYMax slice" aria-hidden="true"><rect width="160" height="200" fill="{back}"/>'
            f'{behind}{hair_back}<path d="M71 116h18v22a9 9 0 0 1-18 0z" fill="{skin}"/><path d="M71 122q9 7 18 0v6q-9 7-18 0z" fill="#000" opacity=".12"/>'
            f'{clothes}<circle cx="46" cy="96" r="6" fill="{skin}"/><circle cx="114" cy="96" r="6" fill="{skin}"/>'
            f'<path d="M46 88c0-22 14-34 34-34s34 12 34 34c0 24-16 37-34 37S46 112 46 88z" fill="{skin}"/>{eyes}'
            f'<path d="M61 86q6-4 11-1M88 85q5-3 11 1" fill="none" stroke="{dark}" stroke-width="2.2" stroke-linecap="round"/>'
            f'<ellipse cx="57" cy="106" rx="6" ry="4" fill="#F87171" opacity=".4"/><ellipse cx="103" cy="106" rx="6" ry="4" fill="#F87171" opacity=".4"/>'
            f'<path d="M78 102q2 2 4 0" fill="none" stroke="#000" stroke-opacity=".3" stroke-width="2" stroke-linecap="round"/>'
            f'<path d="M69 108q11 13 22 0z" fill="#7F1D1D" stroke="{dark}" stroke-width="1.6" stroke-linejoin="round"/>'
            f'<path d="M74 108.6h12v3.6H74z" fill="#fff"/>{hair_front}{extra}</svg>')


KID_BODY = '<path d="M26 200c0-40 16-57 43-64q11 9 22 0c27 7 43 24 43 64z" fill="{}"/>'
KID_COAT = (KID_BODY.format("#FFFFFF") + '<path d="M69 136l11 24 11-24q-11 9-22 0z" fill="{}"/><path d="M69 136l-9 12 20 32M91 136l9 12-20 32v20" fill="none" '
            'stroke="#C9CBDD" stroke-width="2.6" stroke-linejoin="round"/><path d="M46 200v-26M114 200v-26" stroke="#C9CBDD" stroke-width="2.6" stroke-linecap="round"/>')
BOY_HAIR = '<path d="M44 90c-4-28 12-44 36-44s40 14 36 44c-2-10-6-16-12-20-4 3-10 4-15 2-3 3-9 4-13 1-6 3-12 3-17 0-8 3-12 8-15 17z" fill="{}"/>'
BIG_GLASSES = ('<g fill="#fff" fill-opacity=".22" stroke="{}" stroke-width="3"><circle cx="66" cy="95" r="10.5"/><circle cx="94" cy="95" r="10.5"/>'
               '<path d="M76.500 94q3.500-2 7 0" fill="none"/></g>')
PEOPLE = {
    "Student": draw_kid(
        "#D9A27A", "#C7D2FE", KID_BODY.format("#FFFFFF") + '<path d="M26 200c0-40 16-57 40-63l-6 63zM134 200c0-40-16-57-40-63l6 63z" fill="#4F46E5"/>'
        '<path d="M76 142h8l4 34-8 9-8-9z" fill="#DC2626"/><path d="M69 136l11 8 11-8 3 8-9 6-5-6-5 6-9-6z" fill="#fff" stroke="#C9CBDD" stroke-width="1.6"/>'
        '<path d="M46 148l4 52M114 148l-4 52" stroke="#F97316" stroke-width="10"/>', "", BOY_HAIR.format("#231F2E"),
        '<path d="M50 176q15-7 30 0 15-7 30 0v24H50z" fill="#fff" stroke="#1B1B3A" stroke-width="2.4"/><path d="M80 176v24" stroke="#1B1B3A" stroke-width="2.4"/>'
        '<path d="M57 184q9-3 16 0M57 192q9-3 16 0M87 184q9-3 16 0M87 192q9-3 16 0" fill="none" stroke="#A5B4FC" stroke-width="2.2"/>'),
    "Scientist": draw_kid(
        "#E3B18C", "#BAE6FD", KID_COAT.format("#7C3AED"),
        '<circle cx="38" cy="66" r="17" fill="#3B2417"/><circle cx="122" cy="66" r="17" fill="#3B2417"/>',
        '<path d="M44 92c-4-30 12-46 36-46s40 16 36 46c-3-14-12-24-36-26-24 2-33 12-36 26z" fill="#3B2417"/>'
        '<path d="M80 46v20" stroke="#E3B18C" stroke-opacity=".5" stroke-width="2"/><circle cx="47" cy="72" r="4.5" fill="#F472B6"/><circle cx="113" cy="72" r="4.5" fill="#F472B6"/>',
        '<path d="M40 94h8M112 94h8" stroke="#0F766E" stroke-width="6"/><path d="M54 81h52a7 7 0 0 1 7 7v8a9 9 0 0 1-9 9H89q-9-8-18 0H56a9 9 0 0 1-9-9v-8a7 7 0 0 1 7-7z" '
        'fill="#A7F3D0" fill-opacity=".18" stroke="#0F766E" stroke-width="3"/>'
        '<path d="M116 146h16M120 146v14l-14 26a7 7 0 0 0 6 10h24a7 7 0 0 0 6-10l-14-26v-14" fill="#fff" fill-opacity=".9" stroke="#1B1B3A" stroke-width="2.6" stroke-linejoin="round"/>'
        '<path d="M114 176h20l6 12a4 4 0 0 1-4 5h-24a4 4 0 0 1-4-5z" fill="#22C55E"/><circle cx="122" cy="184" r="2.6" fill="#fff"/>'
        '<circle cx="124" cy="138" r="4" fill="#22C55E" opacity=".8"/><circle cx="133" cy="128" r="2.8" fill="#22C55E" opacity=".6"/>'),
    "Engineer": draw_kid(
        "#C68B62", "#FED7AA", KID_BODY.format("#2563EB") + '<path d="M36 200c0-32 8-48 24-58l12 58zM124 200c0-32-8-48-24-58l-12 58z" fill="#F97316"/>'
        '<path d="M38 176l31-4M122 176l-31-4" stroke="#FDE68A" stroke-width="7"/>', "",
        '<path d="M46 92c-1-8 0-16 3-22h62c3 6 4 14 3 22-2-8-5-12-9-15H55c-4 3-7 7-9 15z" fill="#231F2E"/>',
        '<path d="M42 74c0-28 16-41 38-41s38 13 38 41z" fill="#FACC15"/><rect x="34" y="71" width="92" height="9" rx="4.5" fill="#EAB308"/>'
        '<path d="M72 31h16v36H72z" fill="#FDE047"/>'
        '<path d="M22 158l26 26" stroke="#94A3B8" stroke-width="9" stroke-linecap="round"/><path d="M12 150a13 13 0 0 1 17-8l-7 8 6 6 8-7a13 13 0 0 1-22 11z" fill="#94A3B8"/>'
        '<circle cx="46" cy="183" r="9" fill="#C68B62"/>'),
    "Doctor": draw_kid(
        "#E3B18C", "#BBF7D0", KID_COAT.format("#0EA5E9"),
        '<path d="M40 98c0-40 14-56 40-56s40 16 40 56c0 20 3 34 8 44H32c5-10 8-24 8-44z" fill="#DB2777"/>',
        '<path d="M42 100c-6-38 12-58 38-58s44 20 38 58c-3-24-14-38-38-38s-35 14-38 38z" fill="#DB2777"/>'
        '<path d="M43 98c4 20 18 30 37 30s33-10 37-30c4 20 2 36-8 45-15 10-43 10-58 0-10-9-12-25-8-45z" fill="#DB2777"/>'
        '<path d="M54 134q26 17 54 2" fill="none" stroke="#000" stroke-opacity=".15" stroke-width="2.6"/>',
        '<path d="M56 148c-6 20 0 34 14 35M104 148c4 12 4 18 2 26" fill="none" stroke="#1B1B3A" stroke-width="4" stroke-linecap="round"/>'
        '<circle cx="75" cy="184" r="6" fill="#1B1B3A"/><circle cx="106" cy="182" r="9" fill="#C9CBDD" stroke="#1B1B3A" stroke-width="3.4"/>'
        '<circle cx="80" cy="52" r="8" fill="#fff"/><path d="M80 57l-5-5a3 3 0 0 1 5-3.500 3 3 0 0 1 5 3.500z" fill="#DB2777"/>'),
    "Teacher": draw_kid(
        "#D9A27A", "#DDD6FE", KID_BODY.format("#F8FAFC") + '<path d="M34 200c0-34 8-50 27-61l19 61zM126 200c0-34-8-50-27-61l-19 61z" fill="#7C2D12"/>'
        '<path d="M80 146l-15-8v17zM80 146l15-8v17z" fill="#F97316"/><circle cx="80" cy="146.500" r="4" fill="#C2410C"/>',
        "", BOY_HAIR.format("#4A2C17"), BIG_GLASSES.format("#1B1B3A") +
        '<path d="M122 176l22-52" stroke="#A16207" stroke-width="5" stroke-linecap="round"/><circle cx="121" cy="180" r="9" fill="#D9A27A"/>',
        '<rect x="7" y="12" width="146" height="92" rx="5" fill="#14532D" stroke="#A16207" stroke-width="5"/>'
        '<path d="M18 32l7-12 7 12M21 28h8M126 20v12M126 20h7a3 3 0 0 1 0 6h-7 8a3 3 0 0 1 0 6h-8" fill="none" stroke="#fff" stroke-opacity=".85" stroke-width="2.6" '
        'stroke-linecap="round" stroke-linejoin="round"/>'),
    "Pilot": draw_kid(
        "#C68B62", "#A5F3FC", KID_BODY.format("#1E1B4B") + '<path d="M69 136l11 20 11-20q-11 9-22 0z" fill="#fff"/><path d="M76 146h8l3 26-7 8-7-8z" fill="#111827"/>'
        '<path d="M30 172l18-6M29 181l18-6M130 172l-18-6M131 181l-18-6" stroke="#FACC15" stroke-width="4"/>'
        '<path d="M98 160h22M109 155v10" stroke="#FACC15" stroke-width="3.4" stroke-linecap="round"/>', "",
        '<path d="M46 94c-2-10 0-18 4-26h60c4 8 6 16 4 26-2-8-6-12-10-15H56c-4 3-8 7-10 15z" fill="#231F2E"/>',
        '<path d="M34 50c6-18 24-26 46-26s40 8 46 26l-12 16H46z" fill="#1E1B4B"/><path d="M46 64h68v10q-34 11-68 0z" fill="#111827"/>'
        '<path d="M62 50h36M80 42v15" stroke="#FACC15" stroke-width="4" stroke-linecap="round"/>',
        '<path d="M6 40q8-12 20-6 8-6 14 4H10zM122 20q8-10 18-4 10-6 14 4z" fill="#fff"/>'),
}


PEOPLE = {name: drawing(svg, name) for name, svg in PEOPLE.items()}


def people_html(css, only=None):
    """Uploaded photos when the school has them, otherwise the drawn kids."""
    photos = json.loads(school_info(secret("DATABASE_URL")).get("photos") or "[]")
    items = ([(p["name"], f'<img src="{esc(p["src"])}" alt="{esc(p["name"])}">') for p in photos] or list(PEOPLE.items()))[:only or 6]
    # one photo is shown whole and wide; more photos become a neat grid
    css += " q-one" if len(photos) == 1 else " q-two-up" if len(photos) in (2, 4) else ""
    return f'<div class="{css}">' + "".join(
        f"<figure>{picture}{f'<figcaption>{esc(name)}</figcaption>' if name else ''}</figure>" for name, picture in items) + "</div>"


def banner(title, text, extra="", person=""):
    """Page header of the student screens with people on the right."""
    side = f'<div class="q-crew"><figure>{PEOPLE[person]}</figure></div>' if person else people_html("q-crew", 3)
    st.html(f'<div class="q-banner"><div><h2>{title}</h2><p>{text}</p>{extra}</div>{side}</div>')


def photo_data(upload, alone):
    """Prepare a login photo: whole when it is the only one, otherwise cropped to a tile. Returns {name, src} or None."""
    from PIL import Image, ImageOps
    try:
        picture = ImageOps.exif_transpose(Image.open(io.BytesIO(upload.getvalue()))).convert("RGBA")
        clear = picture.getchannel("A").getextrema()[0] < 250
        if clear and picture.getchannel("A").getbbox():
            picture = picture.crop(picture.getchannel("A").getbbox())  # drop the empty border of a cut-out
        if alone:
            picture.thumbnail((1200, 1200))
        else:
            picture = ImageOps.fit(picture, (400, 500), centering=(0.5, 0.3))
        out = io.BytesIO()
        # WebP keeps a transparent background, which JPEG would turn black
        picture.convert("RGBA" if clear else "RGB").save(out, "WEBP", quality=80)
    except Exception:
        return None
    name = Path(upload.name).stem.replace("_", " ").replace("-", " ").strip()
    good_name = not alone and re.fullmatch(r"[^\W\d]+(?: [^\W\d]+){0,2}", name) and len(name) <= 20
    return {"name": name.capitalize() if good_name else "",
            "src": "data:image/webp;base64," + base64.b64encode(out.getvalue()).decode()}


def switch(name):
    """An on/off school setting. Everything is on until the admin turns it off."""
    return school_info(secret("DATABASE_URL")).get(name, "1") == "1"


def question_picture(upload):
    """Shrink and store a picture of a question. Returns (image id, error)."""
    from PIL import Image, ImageOps
    if len(upload.getvalue()) > 10_000_000:
        return "", "The picture must be smaller than 10 MB."
    try:
        picture = ImageOps.exif_transpose(Image.open(io.BytesIO(upload.getvalue()))).convert("RGBA")
        picture.thumbnail((1000, 1000))
        paper = Image.new("RGBA", picture.size, "#FFFFFF")
        paper.alpha_composite(picture)
        out = io.BytesIO()
        paper.convert("RGB").save(out, "WEBP", quality=82)
    except Exception:
        return "", "This picture could not be read. Please use a PNG, JPG or WebP picture."
    data = "data:image/webp;base64," + base64.b64encode(out.getvalue()).decode()
    execute("INSERT INTO images(id, data) VALUES(?,?) ON CONFLICT DO NOTHING", sha(data), data)
    return sha(data), None


@st.cache_data(show_spinner=False, max_entries=200)
def picture_data(url, image_id):
    found = one("SELECT data FROM images WHERE id=?", image_id)
    return found["data"] if found else ""


def picture_html(image_id, alt="Picture for this question"):
    data = picture_data(secret("DATABASE_URL"), image_id) if image_id else ""
    return f'<img class="q-pic" src="{esc(data)}" alt="{esc(alt)}">' if data else ""


def go(page, **extra):
    st.session_state.page = page
    for key, value in extra.items():
        st.session_state[key] = value


def flash(text):
    st.session_state.flash = text


def stats_row(items):
    st.html('<div class="q-stats">' + "".join(
        f'<div class="q-stat"><b>{esc(v)}</b><span>{esc(k)}</span></div>' for k, v in items) + "</div>")


def initials(name):
    return esc("".join(w[0] for w in name.split()[:2]).upper() or "?")


STATUS_MAX = 80


def profiles_on():
    return switch("student_profiles")


def get_profiles(ids):
    """{user id: {photo, status}} for the people on one screen."""
    ids = list(dict.fromkeys(ids))
    if not ids:
        return {}
    return {x["user_id"]: x for x in rows(f"SELECT * FROM profiles WHERE user_id IN ({','.join('?' * len(ids))})", *ids)}


def save_profile(uid, photo=None, status=None):
    """Save only what is given. An empty text removes it."""
    with tx() as run:
        run("INSERT INTO profiles(user_id) VALUES(?) ON CONFLICT DO NOTHING", uid)
        if photo is not None:
            run("UPDATE profiles SET photo=? WHERE user_id=?", photo, uid)
        if status is not None:
            run("UPDATE profiles SET status=? WHERE user_id=?", status, uid)


def avatar(name, profile=None, css="q-av"):
    """Round photo, or the first letters of the name."""
    photo = (profile or {}).get("photo")
    return f'<span class="{css}">' + (f'<img src="{esc(photo)}" alt="">' if photo else initials(name)) + "</span>"


def status_html(profile):
    status = (profile or {}).get("status")
    return f'<div class="q-status">{esc(status)}</div>' if status else ""


def check_status(text):
    """Returns (clean status, error). Phone numbers and links are kept out for the students' privacy."""
    text = " ".join(text.split())
    if re.search(r"https?:|www\.|@\w|\w@|\b[\w-]+\.(?:com|net|org|pk|me|io|app|co)\b", text, re.I) or re.search(r"(?:\d[\s().+-]*){7,}", text):
        return "", "Please do not put a phone number, email, username or link in your status."
    return text[:STATUS_MAX], None


def avatar_data(upload):
    """Square 192 px profile photo. Returns (data uri, error)."""
    from PIL import Image, ImageOps
    data = upload.getvalue()
    if len(data) > 10_000_000:
        return "", "The photo must be smaller than 10 MB."
    try:
        picture = ImageOps.exif_transpose(Image.open(io.BytesIO(data))).convert("RGBA")
        picture = ImageOps.fit(picture, (192, 192), centering=(0.5, 0.3))
        paper = Image.new("RGBA", picture.size, "#E0E7FF")
        paper.alpha_composite(picture)
        out = io.BytesIO()
        paper.convert("RGB").save(out, "WEBP", quality=80)  # a new file, so place and camera details are not kept
    except Exception:
        return "", "This photo could not be read. Please use a PNG, JPG or WebP photo."
    return "data:image/webp;base64," + base64.b64encode(out.getvalue()).decode(), None


# ------------------------------------------------------------------ login screens
def auth_page():
    ss = st.session_state
    mode = ss.setdefault("auth", "login")
    titles = {"login": ("Welcome Back!", "Login to continue your learning journey<br>" + ur("اپنی تعلیم کا سفر جاری رکھیں")),
              "signup": ("Create your account", "Join Qwizly and start earning XP<br>" + ur("نیا اکاؤنٹ بنائیں اور پڑھائی شروع کریں")),
              "forgot": ("Reset password", "We will email you a 6 digit code")}
    with st.container(key="login_page"):
        left, right = st.columns([6, 5], gap="large")
        with left:
            st.html(f'<div class="q-poster"><h1>What will you become?</h1><p>Every question you answer takes you one step closer.</p>'
                    f'{people_html("q-people")}</div>')
        with right:
            st.html(f'<div class="q-mid">{logo(60)}{school_line()}<div class="q-big">{titles[mode][0]}</div>'
                    f'<div class="q-meta">{titles[mode][1]}</div></div>')
            auth_forms(ss, mode)


def auth_forms(ss, mode):
    if ss.get("auth_error"):
        st.error(ss.pop("auth_error"))

    if mode == "login":
        with st.form("login"):
            email = st.text_input("Roll No, Teacher ID or Email", max_chars=200, placeholder="For example: STU-101")
            password = st.text_input("Password", type="password", max_chars=200)
            remember = st.checkbox(f"Remember me for {REMEMBER_DAYS} days", help="Do not use this on a shared computer.")
            sent = st.form_submit_button("Continue", type="primary", width="stretch")
        if sent:
            uid, error = log_in(email, password)
            if error:
                st.error(error)
            else:
                begin_session(uid, remember)
                st.rerun()
        if google_on() and st.button("Continue with Google", width="stretch"):
            ss.pop("signed_out", None)
            st.login()
        st.button("Forgot password?", type="tertiary", on_click=lambda: ss.update(auth="forgot"))
        if switch("allow_signup"):
            st.button("Don't have an account? **Sign Up**", type="tertiary", on_click=lambda: ss.update(auth="signup"))
        else:
            st.caption("New student? Your school gives you a Roll No and password.")
        if not (secret("ADMIN_EMAIL") and secret("ADMIN_PASSWORD")):
            st.info("App owner: add ADMIN_EMAIL and ADMIN_PASSWORD in the app secrets to open the admin panel.")

    elif mode == "signup" and not switch("allow_signup"):
        st.info("New accounts are made by the school. Please ask your admin.")
        st.button("Back to login", type="tertiary", on_click=lambda: ss.update(auth="login"))

    elif mode == "signup":
        with st.form("signup"):
            name = st.text_input("Name", max_chars=80)
            email = st.text_input("Email (optional)", max_chars=200)
            password = st.text_input("Password (6 or more characters)", type="password", max_chars=200)
            again = st.text_input("Confirm password", type="password", max_chars=200)
            classes = st.multiselect("Class (you can choose more than one)", class_names(), placeholder="Choose your class")
            st.caption("You get your Roll No automatically after you sign up.")
            sent = st.form_submit_button("Sign Up", type="primary", width="stretch")
        if sent:
            uid, error = ((None, "Choose your class.") if not classes else
                          (None, "The two passwords are not the same.") if password != again else
                          sign_up(name, email, password, join_classes(classes)))
            if error:
                st.error(error)
            else:
                begin_session(uid)
                ss.show_roll = True
                st.rerun()
        st.button("Already have an account? **Log in**", type="tertiary", on_click=lambda: ss.update(auth="login"))

    else:
        if not smtp_ready():
            st.info("Password emails are not set up yet. Please ask your admin to set a new password for you.")
        elif not ss.get("otp_email"):
            with st.form("otp_send"):
                email = st.text_input("Email", max_chars=200)
                sent = st.form_submit_button("Send code", type="primary", width="stretch")
            if sent:
                error = send_otp(email)
                if error:
                    st.error(error)
                else:
                    ss.otp_email = email.strip().lower()
                    st.rerun()
        else:
            st.success(f"If {md(ss.otp_email)} has an account, a code is on its way.")
            with st.form("otp_check"):
                code = st.text_input("6 digit code", max_chars=6)
                password = st.text_input("New password (6 or more characters)", type="password", max_chars=200)
                sent = st.form_submit_button("Change password", type="primary", width="stretch")
            if sent:
                error = reset_with_otp(ss.otp_email, code, password)
                if error:
                    st.error(error)
                else:
                    ss.pop("otp_email")
                    ss.auth = "login"
                    flash("Password changed. Please log in.")
                    st.rerun()
            st.button("Send a new code", type="tertiary", on_click=lambda: ss.pop("otp_email", None))
        st.button("Back to login", type="tertiary", on_click=lambda: ss.update(auth="login"))


# ------------------------------------------------------------------ student screens
def live_quizzes(user):
    """Papers this student can see, each with a group: open, done, upcoming or missed."""
    found = rows("""SELECT q.*, c.title AS category, c.icon, c.classes AS cat_classes, c.students AS cat_students, COALESCE(b.n,0) AS bank, COALESCE(p.n,0) AS plays
                    FROM quizzes q JOIN categories c ON c.id=q.category_id
                    LEFT JOIN (SELECT quiz_id, COUNT(*) AS n FROM questions GROUP BY quiz_id) b ON b.quiz_id=q.id
                    LEFT JOIN (SELECT quiz_id, COUNT(*) AS n FROM results GROUP BY quiz_id) p ON p.quiz_id=q.id
                    WHERE q.status IN ('published','closed') AND c.active=1 ORDER BY plays DESC, q.created_at DESC""")
    mine = {}
    for r in rows("SELECT id, quiz_id, score FROM results WHERE user_id=? ORDER BY submitted_at", user["id"]):
        mine.setdefault(r["quiz_id"], []).append(r)
    out = []
    for q in found:
        tries = mine.get(q["id"], [])
        q["used"], q["best"] = len(tries), max((r["score"] for r in tries), default=None)
        q["last_result"] = tries[-1]["id"] if tries else None
        state = quiz_state(q)
        full = q["max_attempts"] and q["used"] >= q["max_attempts"]
        if user["role"] == "student" and not paper_is_for(q, user):
            if not tries:
                continue
            full = True  # not for this student any more: the result stays, but it cannot be taken again
        q["group"] = ("done" if full else state if state in ("open", "upcoming") else "done" if q["used"] else "missed")
        out.append(q)
    return out


def play(uid, quiz_id):
    a = start_attempt(uid, quiz_id)
    if not a:
        flash("You cannot start this quiz now. It may be closed, or you have used all your attempts.")
        return
    if a["quiz_id"] != quiz_id:
        flash("Please finish this quiz first.")
    # keeps the student logged in if the page reloads, but only until this quiz is over
    if st.session_state.get("token_until", 0) < a["deadline"] and not google_email():
        give_token(uid, max(60, a["deadline"] - now() + 60))
        st.session_state.quiz_token = True
    go("play", q_index=a["answers"].index(None) if None in a["answers"] else 0)


@st.dialog("Before you start")
def start_dialog(user, q):
    st.html(f'<div class="q-name">{esc(q["icon"])} {esc(q["title"])}</div><div class="q-meta">{esc(q["category"])}, {q["test_type"]} test</div>')
    stats_row([("Questions", q["question_count"] or q["bank"]), ("Minutes", q["minutes"]), ("Marks each", num(q["marks"]))])
    left = q["max_attempts"] - q["used"]
    rules = ["The timer starts when you press Start quiz. It does not stop, even if you close the app.",
             f"A wrong answer cuts {num(q['minus'])} marks. A skipped question cuts nothing." if q["minus"] else
             "There is no cut for a wrong answer, so try every question.",
             ("This is your last attempt." if left == 1 else f"You have {left} attempts left.") if q["max_attempts"] else
             "You can take this quiz again.",
             "Your answers are saved after every tap."]
    if q["pass_mark"]:
        rules.append(f"You need {num(q['pass_mark'])}% or more to pass.")
    if q["watch"]:
        rules.append("Your teacher can see how many times you leave this page during the quiz.")
    st.markdown("\n".join(f"- {r}" for r in rules))
    if st.button("Start quiz", key="cta_start", type="primary", width="stretch"):
        play(user["id"], q["id"])
        st.rerun()


def quiz_cards(user, quizzes, where):
    if not quizzes:
        st.html('<div class="q-empty">No quizzes here right now.</div>')
    for q in quizzes:
        with st.container(border=True, key=f"card_{where}_{q['id']}"):
            facts = [q["category"], q["test_type"], f"{q['question_count'] or q['bank']} questions", f"{q['minutes']} min"]
            if q["minus"]:
                facts.append(f"-{num(q['minus'])} for a wrong answer")
            if q["max_attempts"]:
                facts.append(f"{q['used']} of {q['max_attempts']} attempts used")
            if q["group"] == "upcoming":
                facts.append("Opens " + when(q["opens"]))
            elif q["group"] == "open" and q["closes"]:
                facts.append("Closes " + when(q["closes"]))
            best = f'<div class="q-meta">Best score: <b>{q["best"]:g}%</b>{grade_tag(q["best"])}</div>' if q["used"] else ""
            st.html(f'<div class="q-name">{esc(q["icon"])} {esc(q["title"])}'
                    f'<span class="q-tag q-{q["difficulty"]}">{q["difficulty"]}</span></div>'
                    f'<div class="q-meta">{facts_html(facts)}</div>{best}')
            if q["group"] == "open":
                a, b = st.container(key=f"row_go_{where}_{q['id']}").columns(2) if q["used"] else (st, st)
                if a.button(":material/replay: Play again" if q["used"] else ":material/play_arrow: Play", key=f"cta_{where}_{q['id']}",
                            type="primary", width="stretch"):
                    start_dialog(user, q)
            else:
                b = st
            if q["used"]:
                b.button("See last result", key=f"last_{where}_{q['id']}", width="stretch", on_click=go, args=("result",),
                         kwargs={"result_id": q["last_result"]})


def notices_html(user):
    found = rows("SELECT * FROM notices WHERE (expires=0 OR expires>?) ORDER BY created_at DESC LIMIT 30", now())
    found = [n for n in found if not n["class_name"] or user["role"] != "student" or
             n["class_name"].casefold() in [c.casefold() for c in split_classes(user["class_name"])]]
    return "".join(f'<div class="q-note"><div class="q-name">{esc(n["title"])}</div>{picture_html(n["image"], n["title"])}'
                   f'<div class="q-body">{esc(n["body"])}</div><div class="q-meta">{when(n["created_at"])}</div></div>' for n in found[:3])


def start_practice(user, quiz_id=None):
    pool = mistakes(user, quiz_id)
    if not pool:
        flash("No mistakes to practise. Well done!")
        return
    random.shuffle(pool)
    go("practice", practice={"qs": pool[:20], "i": 0, "pick": None, "good": 0})


def home_page(user):
    brand_bar()
    streak = live_streak(user)
    fire = f'<span class="q-tag q-Medium">{streak} day streak</span>' if streak else ""
    banner(f'Hello, {esc(user["name"].split()[0])}!', "Ready to test your knowledge today?<br>" + ur("آج پڑھائی جاری رکھیں"), fire)
    if st.session_state.get("show_roll"):
        st.success(f"Your Roll No is **{md(user['roll_no'])}**. Write it down: you can log in with it. It is also in your Profile.")
    notes = notices_html(user)
    if notes:
        st.html(notes)
    if user["role"] == "student" and not user["class_name"]:
        st.info("Choose your class in Profile > Edit profile, so you can see the papers of your class.")
    a = open_attempt(user["id"])
    if a and now() >= a["deadline"]:
        finish_attempt(user["id"])
        st.info(f"Time is over for **{md(a['quiz_title'])}**. Your answers were submitted. See the result in Profile.")
    elif a:
        st.warning(f"Your quiz **{md(a['quiz_title'])}** is still running.")
        st.button("Resume quiz", key="cta_resume", type="primary", width="stretch", on_click=play,
                  args=(user["id"], a["quiz_id"]))
    find = st.text_input("Search quizzes", placeholder="Search quizzes...", label_visibility="collapsed", key="find")
    quizzes = live_quizzes(user)
    if find.strip():
        word = find.strip().lower()
        quiz_cards(user, [q for q in quizzes if word in (q["title"] + " " + q["category"]).lower()], "find")
        return
    s = user_stats(user["id"])
    stats_row([("Total XP", f"{s['xp']:,}"), ("Quizzes Taken", s["taken"]), ("Accuracy", f"{s['accuracy']}%")])
    if s["taken"]:
        st.button(":material/fitness_center: Practise my mistakes", key="practise_home", width="stretch", on_click=start_practice, args=(user,))
    st.subheader("Categories")
    cats = [c for c in rows("SELECT * FROM categories WHERE active=1 ORDER BY sort_order, title")
            if user["role"] != "student" or in_audience(c["classes"], c["students"], user)]
    for i in range(0, len(cats), 3):
        with st.container(key=f"row_cats{i}"):
            for col, c in zip(st.columns(3), cats[i:i + 3]):
                with col, st.container(key=f"tile_{c['id']}"):
                    icon = f'<img src="{esc(c["image"])}" alt="">' if c["image"] else esc(c["icon"])
                    st.html(f'<div class="q-tile">{icon}</div>')
                    st.button(md(c["title"]), key=f"cat_{c['id']}", width="stretch", on_click=go, args=("quizzes",),
                              kwargs={"cat_filter": c["title"]})
    st.subheader("Featured Quizzes")
    # papers not tried yet come first
    ready = sorted((q for q in quizzes if q["group"] == "open"), key=lambda q: q["used"] > 0)
    quiz_cards(user, ready[:4], "home")
    soon = sorted((q for q in quizzes if q["group"] == "upcoming"), key=lambda q: q["opens"])
    if soon:
        st.subheader("Coming soon")
        quiz_cards(user, soon[:3], "soon")


def quizzes_page(user):
    banner("Quizzes", "Choose a paper and start.", person="Scientist")
    quizzes = live_quizzes(user)
    groups = {"open": "Open", "done": "Completed", "upcoming": "Upcoming", "missed": "Missed"}
    group = st.radio("Show", list(groups), horizontal=True, key="quiz_group", format_func=lambda g:
                     f"{groups[g]} ({sum(q['group'] == g for q in quizzes)})")
    quizzes = [q for q in quizzes if q["group"] == group]
    names = ["All"] + sorted({q["category"] for q in quizzes})
    wanted = st.session_state.get("cat_filter", "All")
    if wanted not in names:
        names.append(wanted)
    category = st.selectbox("Category", names, key="cat_filter")
    level = st.radio("Difficulty", ["All"] + LEVELS, horizontal=True)
    quiz_cards(user, [q for q in quizzes if category in ("All", q["category"]) and level in ("All", q["difficulty"])],
               "list")


def timer(deadline):
    """The browser counts the seconds itself. The server only looks in now and then, so 200 students are no problem."""
    wait = deadline - now() + 1
    st.fragment(show_timer, run_every=wait if wait <= 30 else 20)(deadline, wait <= 30)


def show_timer(deadline, last_look):
    left = deadline - now()
    if left <= 0 or (left <= 29 and not last_look):
        st.rerun()  # the full run submits when time is over, or plans the last look
    st.html(f'''<div class="q-line"><span>Time left</span><span class="q-time {"q-low" if left < 60 else ""}" role="timer">{clock(left)}</span></div>
<script>(() => {{ const end = Date.now() + {left} * 1000; clearInterval(window.qwizlyTimer);
window.qwizlyTimer = setInterval(() => {{ const box = document.querySelector(".q-time"); if (!box) return;
const s = Math.max(0, Math.round((end - Date.now()) / 1000));
box.textContent = String(Math.floor(s / 60)).padStart(2, "0") + ":" + String(s % 60).padStart(2, "0");
box.classList.toggle("q-low", s < 60); }}, 500); }})();</script>''', unsafe_allow_javascript=True)


def watch_page(attempt_id):
    """Counts how often the student leaves the page. The hidden button tells the server."""
    st.button("Left the page", key="away_tick", on_click=count_away, args=(attempt_id,))
    st.html("""<div></div><script>(() => { if (window.qwizlyAway) document.removeEventListener("visibilitychange", window.qwizlyAway);
window.qwizlyAway = () => { const b = document.querySelector(".st-key-away_tick button");
if (document.visibilityState === "hidden" && b) b.click(); };
document.addEventListener("visibilitychange", window.qwizlyAway); })();</script>""", unsafe_allow_javascript=True)


def submit_quiz(uid):
    result_id = finish_attempt(uid)
    ss = st.session_state
    if ss.pop("quiz_token", False) and ss.get("token"):  # this login was only for the running quiz
        execute("DELETE FROM tokens WHERE hash=?", sha(ss.pop("token")))
        ss.pop("token_until", None)
        cookie_js("", 0)
    if result_id:
        go("result", result_id=result_id, party=True)
    else:
        go("home")


def move(step):
    st.session_state.q_index = st.session_state.get("q_index", 0) + step


def play_page(user):
    a = open_attempt(user["id"])
    if not a:
        go("home")
        st.rerun()
    if now() >= a["deadline"]:
        flash("Time is over. Your quiz was submitted.")
        submit_quiz(user["id"])
        st.rerun()
    total = len(a["questions"])
    i = min(max(st.session_state.get("q_index", 0), 0), total - 1)
    st.session_state.q_index = i
    q = a["questions"][i]
    st.html(f'<div class="q-name">{esc(a["quiz_title"])}</div>')
    timer(a["deadline"])
    st.html(f'<div class="q-line"><span>{i + 1} of {total}</span><span>{round(100 * (i + 1) / total)}%</span></div>'
            f'<div class="q-bar"><i style="width:{100 * (i + 1) / total}%"></i></div>')
    st.html(f'<div class="q-ask">{esc(q["q"])}{picture_html(q.get("m"))}</div>')
    for n, option in enumerate(q["o"]):
        chosen = a["answers"][i] == n
        st.button(f"**{'✓' if chosen else LETTERS[n]}** {md(option)}", key=f"opt_{i}_{n}", width="stretch",
                  type="primary" if chosen else "secondary", on_click=save_answer, args=(user["id"], a["id"], i, n))
    left = sum(x is None for x in a["answers"])
    flagged = i in a["flags"]
    with st.container(key="row_tools"):
        x, y = st.columns(2)
        x.button(":material/bookmark_remove: Remove mark" if flagged else ":material/bookmark_add: Mark for later", key="flag", type="tertiary",
                 width="stretch", on_click=flag_question, args=(user["id"], a["id"], i))
        y.button(":material/backspace: Clear answer", key="clear", type="tertiary", width="stretch", disabled=a["answers"][i] is None,
                 on_click=save_answer, args=(user["id"], a["id"], i, None))
    with st.container(key="row_move"):
        back, ahead = st.columns(2)
        back.button("← Previous", width="stretch", disabled=i == 0, on_click=move, args=(-1,))
        if i < total - 1:
            ahead.button("Next →", key="cta_next", type="primary", width="stretch", on_click=move, args=(1,))
        elif ahead.button("Finish quiz", key="cta_submit", type="primary", width="stretch"):
            finish_dialog(user["id"], a)
    marks = "".join(f".st-key-pal_{n} button{{border-color:#F97316!important;border-style:dashed!important}}" for n in a["flags"])
    st.html(f"<style>.st-key-pal_{i} button{{outline:3px solid #F97316;outline-offset:2px}}{marks}</style>")
    with st.expander(f"All questions ({total - left} of {total} answered" + (f", {len(a['flags'])} marked" if a["flags"] else "") + ")"):
        st.caption("Filled: answered. Dashed orange: marked for later.")
        with st.container(key="nums_play"):
            for n, col in enumerate(st.columns(total)):
                col.button(str(n + 1), key=f"pal_{n}", width="stretch",
                           type="secondary" if a["answers"][n] is None else "primary", on_click=go, args=("play",),
                           kwargs={"q_index": n})
        if i < total - 1 and st.button("Finish early", key="finish_early"):
            finish_dialog(user["id"], a)
    if a["watch"]:
        watch_page(a["id"])


@st.dialog("Finish this quiz?")
def finish_dialog(uid, a):
    missing = [n for n, x in enumerate(a["answers"]) if x is None]
    stats_row([("Answered", len(a["answers"]) - len(missing)), ("Not answered", len(missing)), ("Marked", len(a["flags"]))])
    for label, group in (("Not answered", missing), ("Marked for later", a["flags"])):
        if group:
            st.write(f"{label}: question " + ", ".join(str(n + 1) for n in group))
            if st.button(f"Go to question {group[0] + 1}", key=f"jump_{label}", width="stretch"):
                go("play", q_index=group[0])
                st.rerun()
    st.write("You cannot change your answers after submitting.")
    if st.button("Submit my answers", key="cta_final", type="primary", width="stretch"):
        submit_quiz(uid)
        st.rerun()


def practice_page(user):
    p = st.session_state.get("practice")
    if not p:
        go("home")
        st.rerun()
    total = len(p["qs"])
    if p["i"] >= total:
        st.html(f'<div class="q-mid">{TROPHY}<div class="q-big">Practice finished</div>'
                f'<div class="q-meta">You got {p["good"]} of {total} right this time.</div></div>')
        st.button("Practise again", type="primary", width="stretch", on_click=start_practice, args=(user,))
        st.button("Go to Home", width="stretch", on_click=go, args=("home",))
        return
    q, pick = p["qs"][p["i"]], p["pick"]
    st.html(f'<div class="q-line"><span>Practice: {p["i"] + 1} of {total}</span><span>{p["good"]} right</span></div>'
            f'<div class="q-bar"><i style="width:{100 * (p["i"] + (pick is not None)) / total}%"></i></div>')
    st.caption("No timer, no marks and no XP. Just learn from your mistakes.")
    if pick is None:
        st.html(f'<div class="q-ask">{esc(q["q"])}{picture_html(q.get("m"))}</div>')
        for n, option in enumerate(q["o"]):
            st.button(f"**{LETTERS[n]}** {md(option)}", key=f"opt_p{p['i']}_{n}", width="stretch", on_click=practice_pick, args=(n,))
    else:
        (st.success if pick == q["c"] else st.error)("Correct!" if pick == q["c"] else f"Not yet. The right answer is {LETTERS[q['c']]}.")
        st.html(review_html([{**q, "a": pick}], p["i"] + 1))
        st.button("Next →", key="cta_practice", type="primary", width="stretch", on_click=practice_next)
    st.button("Stop practice", key="stop_practice", type="tertiary", on_click=go, args=("home",))


def practice_pick(n):
    p = st.session_state.practice
    if p["pick"] is None:
        p["pick"] = n
        p["good"] += n == p["qs"][p["i"]]["c"]


def practice_next():
    p = st.session_state.practice
    p["i"], p["pick"] = p["i"] + 1, None


def result_page(user):
    r = one("SELECT * FROM results WHERE id=? AND user_id=?", st.session_state.get("result_id", ""), user["id"])
    if not r:
        go("home")
        st.rerun()
    score = r["score"]
    shown = f"{score:g}%"
    title = ("Excellent!" if score > BADGE_ABOVE else "Well done!" if score >= 60 else
             "Good try!" if score >= 40 else "Keep practising!")
    attempt = one("SELECT COUNT(*) AS n FROM results WHERE user_id=? AND quiz_id=? AND submitted_at<=?",
                  user["id"], r["quiz_id"], r["submitted_at"])["n"]
    quiz = next((q for q in live_quizzes(user) if q["id"] == r["quiz_id"]), None)
    limit = f" of {quiz['max_attempts']}" if quiz and quiz["max_attempts"] else ""
    if st.session_state.pop("party", False) and score > BADGE_ABOVE:
        st.balloons()
    st.html(f'<div class="q-mid">{TROPHY if score >= 60 else ""}'
            f'<div class="q-big">{title}</div><div class="q-meta">{esc(r["quiz_title"])}</div>'
            f'<div class="q-meta">{facts_html([r["test_type"] + " test", f"Attempt {attempt}{limit}", when(r["submitted_at"])])}</div>'
            f'<div class="q-ring" style="background:conic-gradient(#22C55E {score}%,#E4E3F8 0)"><div>{shown}</div></div>'
            + f'<div class="q-name">{num(r["marks"])} / {num(r["total_marks"])} marks{grade_tag(score)}{pass_tag(r)}</div>'
            + ('<span class="q-badge">Top Performer!</span>' if score > BADGE_ABOVE else "") + "</div>")
    items = [("Correct", r["correct"]), ("Wrong", r["wrong"]), ("Time", clock(r["seconds"])), ("XP", f"+{r['xp']}")]
    if r["skipped"]:
        items.insert(2, ("Skipped", r["skipped"]))
    stats_row(items)
    st.caption(md(r["xp_note"]))
    text = f"I scored {shown} in \"{r['quiz_title']}\" on Qwizly and earned {r['xp']} XP! Learn. Play. Win."
    st.link_button(":material/share: Share Score on WhatsApp", "https://wa.me/?text=" + quote(text), width="stretch")
    st.download_button(":material/print: Download result card", result_card(r, user), file_name(r["quiz_title"]) + "_result_card.html",
                       "text/html", width="stretch")
    if review_open(quiz):
        st.button("Review Answers", type="primary", width="stretch", on_click=go, args=("review",))
        if r["wrong"] or r["skipped"]:
            st.button(":material/fitness_center: Practise the questions I missed", width="stretch", on_click=start_practice,
                      args=(user, r["quiz_id"]))
    else:
        st.info("You can review the answers after your last attempt, or when the paper closes.")
    if quiz and quiz["group"] == "open":
        if st.button("Retake Quiz", width="stretch"):
            start_dialog(user, quiz)
    st.button("Go to Home", width="stretch", on_click=go, args=("home",))


def print_page(title, body, sign=True):
    return print_pages(title, [body], sign)


def print_pages(title, bodies, sign=True):
    """Printable pages with the school's name, one for each body. The browser's print window can also save them as a PDF."""
    school = school_info(secret("DATABASE_URL"))
    badge, css = f'<img src="{esc(school["school_logo"])}" alt="">' if school.get("school_logo") else logo(64), ""
    if len(bodies) > 1:  # the logo is written once in the file and not once for each student
        css = f'.badge{{width:80px;height:64px;background:url("{re.search(r'src="([^"]+)"', badge)[1]}") 0 50%/contain no-repeat}}'
        badge = '<div class="badge"></div>'
    pages = "".join(f"""<main><header>{badge}<div><h1>{esc(school.get("school_name") or "Qwizly")}</h1>
<p>{esc(school.get("school_line") or "Learn. Play. Win.")}</p></div></header>{body}
{'<div class="sign">Teacher&#39;s signature</div>' if sign else ""}</main>""" for body in bodies)
    return f"""<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width">
<title>{esc(title)}</title><style>
body{{font-family:Nunito,'Segoe UI',Arial,sans-serif;color:#1B1B3A;margin:0;background:#F6F7FB}}
main{{max-width:720px;margin:24px auto;background:#fff;border:1px solid #C9CBDD;border-top:6px solid #4F46E5;border-radius:8px;padding:32px}}
header{{display:flex;gap:16px;align-items:center;border-bottom:1px solid #C9CBDD;padding-bottom:16px}}
header img{{height:64px;max-width:110px;object-fit:contain}}h1{{font-size:22px;margin:0}}header p{{margin:4px 0 0;color:#5B5D78}}
h2{{font-size:18px;margin:22px 0 10px}}table{{width:100%;border-collapse:collapse}}
th,td{{text-align:left;padding:8px 6px;border-bottom:1px solid #DCDDEA}}th{{font-weight:600;color:#5B5D78}}
.sum{{display:flex;justify-content:space-between;margin-top:22px;background:#EEF0FF;border-radius:8px;padding:16px 20px}}
.sum b{{display:block;font-size:24px}}.sign{{margin:64px 0 0 auto;width:220px;border-top:1px solid #1B1B3A;text-align:center;padding-top:6px}}
.q{{break-inside:avoid;margin:0 0 16px;white-space:pre-wrap;unicode-bidi:plaintext}}.q img{{display:block;max-width:60%;max-height:240px;margin:8px 0}}
.o{{display:grid;grid-template-columns:1fr 1fr;gap:4px 20px;margin-top:6px;white-space:normal}}.key{{break-before:page}}
.key div{{display:grid;grid-template-columns:repeat(auto-fill,minmax(70px,1fr));gap:6px}}
.fill{{display:flex;gap:24px;margin:16px 0}}.fill span{{flex:1;border-bottom:1px solid #1B1B3A;padding-bottom:4px}}
{css}main+main{{break-before:page}}.note{{border-bottom:1px solid #1B1B3A;min-height:26px;margin-top:22px}}.small{{color:#5B5D78;font-size:13px}}
button{{display:block;margin:20px auto;padding:12px 24px;border:0;border-radius:8px;background:#4F46E5;color:#fff;font-size:16px}}
@media print{{button{{display:none}}body{{background:#fff}}main{{margin:0 auto;border:0;padding:0;max-width:none}}
*{{print-color-adjust:exact;-webkit-print-color-adjust:exact}}}}
</style></head><body>{pages}
<button onclick="print()">Print or save as PDF</button></body></html>""".encode()


def facts_table(lines):
    return "<table>" + "".join(f"<tr><th style='width:38%'>{k}</th><td dir='auto'>{esc(v)}</td></tr>" for k, v in lines if v != "") + "</table>"


def sum_strip(marks, total, score):
    return (f'<div class="sum"><div>Marks<b>{num(marks)} / {num(total)}</b></div><div>Percent<b>{score:g}%</b></div>'
            f'<div>Grade<b>{grade(score)}</b></div></div>')


def result_card(r, person):
    lines = [("Student", person["name"]), ("Roll No", person["roll_no"]), ("Class", person["class_name"]),
             ("Paper", r["quiz_title"]), ("Test type", r["test_type"]), ("Date", when(r["submitted_at"])),
             ("Correct", r["correct"]), ("Wrong", r["wrong"]), ("Not answered", r["skipped"]), ("Time taken", clock(r["seconds"]))]
    if pass_text(r):
        lines.append(("Result", f"{pass_text(r)} (pass mark {num(r['pass_mark'])}%)"))
    return print_page("Result card", "<h2>Result card</h2>" + facts_table(lines) + sum_strip(r["marks"], r["total_marks"], r["score"]))


def progress_report(person, results):
    """All papers of one student on one page, for parents. The best attempt of each paper is counted."""
    best = {}
    for r in results:
        if r["quiz_id"] not in best or r["score"] > best[r["quiz_id"]]["score"]:
            best[r["quiz_id"]] = r
    papers = sorted(best.values(), key=lambda r: r["submitted_at"])
    got, full = sum(r["marks"] for r in papers), sum(r["total_marks"] for r in papers)
    lines = "".join(f"<tr><td dir='auto'>{esc(r['quiz_title'])}</td><td>{r['test_type']}</td><td>{when(r['submitted_at']).split(',')[0]}</td>"
                    f"<td>{num(r['marks'])} / {num(r['total_marks'])}</td><td>{r['score']:g}%</td><td>{grade(r['score'])}</td></tr>" for r in papers)
    return print_page("Progress report", "<h2>Progress report</h2>" + facts_table(
        [("Student", person["name"]), ("Roll No", person["roll_no"]), ("Class", person["class_name"]), ("Papers taken", len(papers)),
         ("Report date", when(now()).split(",")[0])]) +
        f"<h2>Papers</h2><table><tr><th>Paper</th><th>Type</th><th>Date</th><th>Marks</th><th>Percent</th><th>Grade</th></tr>{lines}</table>" +
        sum_strip(got, full, round(100 * got / full, 1) if full else 0))


def question_paper(quiz, bank, with_key):
    """The paper for a written test, with an answer key on its own page."""
    body = (f'<h2 dir="auto">{esc(quiz["title"])}</h2><div>{esc(quiz["category"] or "")} &nbsp; Time: {quiz["minutes"]} minutes &nbsp; '
            f'Total marks: {num(len(bank) * quiz["marks"])}</div><div class="fill"><span>Name:</span><span>Roll No:</span><span>Date:</span></div>')
    for n, q in enumerate(bank, 1):
        options = "".join(f'<span dir="auto">({LETTERS[k]}) {esc(o)}</span>' for k, o in enumerate(json.loads(q["options"])))
        body += f'<div class="q">{n}. {esc(q["question"])}{picture_html(q["image"])}<div class="o">{options}</div></div>'
    if with_key:
        body += '<section class="key"><h2>Answer key</h2><div>' + "".join(
            f'<span>{n}. <b>{LETTERS[q["correct"]]}</b></span>' for n, q in enumerate(bank, 1)) + "</div></section>"
    return print_page(quiz["title"], body, sign=False)


def review_html(detail, first=1, only_wrong=False):
    out = []
    for n, d in enumerate(detail, first):
        if only_wrong and d["a"] == d["c"]:
            continue
        lines = ""
        for k, option in enumerate(d["o"]):
            css = "q-good" if k == d["c"] else "q-bad" if k == d["a"] else ""
            note = " ✓ Correct" if k == d["c"] else " ✗" if k == d["a"] else ""
            note += " (your answer)" if k == d["a"] else ""
            lines += f'<div class="q-opt {css}">{LETTERS[k]}. {esc(option)}<b>{note}</b></div>'
        skipped = '<div class="q-meta">Not answered</div>' if d["a"] is None else ""
        why = f'<div class="q-meta" style="margin-top:8px"><b>Explanation:</b> {esc(d["e"])}</div>' if d["e"] else ""
        out.append(f'<div class="q-rev"><div class="q-name" style="white-space:pre-wrap">{n}. {esc(d["q"])}</div>'
                   f'{picture_html(d.get("m"))}{skipped}{lines}{why}</div>')
    return "".join(out)


def review_open(quiz):
    """Correct answers stay hidden while the student can still retake a paper with limited attempts.

    `quiz` is a row of live_quizzes, or None when the paper is gone."""
    return not (quiz and quiz["max_attempts"] and quiz["group"] == "open")


def review_page(user):
    r = one("SELECT * FROM results WHERE id=? AND user_id=?", st.session_state.get("result_id", ""), user["id"])
    if not r or not review_open(next((q for q in live_quizzes(user) if q["id"] == r["quiz_id"]), None)):
        go("home")
        st.rerun()
    banner("Review Answers", ur("غلط جوابات دیکھیں"), person="Teacher")
    detail = json.loads(r["detail"])
    show = st.radio("Show", ["All questions", "Only my mistakes"], horizontal=True, label_visibility="collapsed")
    st.html(review_html(detail, only_wrong=show != "All questions") or '<div class="q-empty">No mistakes in this quiz. Excellent!</div>')
    if switch("student_reports"):
        report_form(user, r, detail)
    st.button("Back to result", type="primary", width="stretch", on_click=go, args=("result",))


REASONS = ["The marked answer is wrong", "Spelling mistake", "The question is not clear", "The picture is missing", "Something else"]


def report_form(user, r, detail):
    done = {x["question_id"] for x in rows("SELECT question_id FROM reports WHERE user_id=? AND quiz_id=?", user["id"], r["quiz_id"])}
    left = {n: d for n, d in enumerate(detail, 1) if d.get("i") and d["i"] not in done}
    if not left:
        return
    with st.expander(":material/flag: Report a mistake in a question"):
        with st.form("report", clear_on_submit=True):
            n = st.selectbox("Question", list(left), format_func=lambda n: f"{n}. {left[n]['q'][:80]}" if n in left else "?")
            reason = st.selectbox("What is wrong?", REASONS)
            note = st.text_input("Note (optional)", max_chars=300)
            sent = st.form_submit_button("Send to teacher", type="primary", width="stretch")
    if sent and n in left:
        # nothing is saved when the teacher has deleted the question
        made = execute("INSERT INTO reports(id, question_id, quiz_id, user_id, reason, note, created_at) "
                       "SELECT ?, id, quiz_id, ?, ?, ?, ? FROM questions WHERE id=? ON CONFLICT DO NOTHING",
                       new_id(), user["id"], reason, note.strip(), now(), left[n]["i"])
        flash("Thank you! Your teacher will check this question." if made else "This question was removed or already reported.")
        st.rerun()


def leaderboard_page(user):
    banner("Leaderboard", "Top Performers", person="Pilot")
    period = st.radio("Period", ["Weekly", "Monthly", "All Time"], horizontal=True, label_visibility="collapsed")
    mine = split_classes(user["class_name"]) if user["role"] == "student" else []
    group = st.radio("Students", [""] + mine, horizontal=True, label_visibility="collapsed",
                     format_func=lambda c: c or "Everyone") if mine else ""
    board = leaderboard(period, group)
    if not board:
        st.info("No XP earned in this period yet. Play a quiz and take the first place!")
        return
    listed = board[3:10] + [b for b in board[10:] if b["id"] == user["id"]]
    faces = get_profiles([b["id"] for b in board[:3] + listed]) if profiles_on() else {}
    pods = ""
    for spot, height, color, medal in ((1, 84, "#A5B4FC", ""), (0, 116, "#4F46E5", CROWN), (2, 60, "#C7D2FE", "")):
        if spot < len(board):
            b = board[spot]
            pods += (f'<div><div class="q-crown">{medal}</div>{avatar(b["name"], faces.get(b["id"]), "q-av q-av-pod")}'
                     f'<div>{esc(b["name"])}{" (You)" if b["id"] == user["id"] else ""}</div>'
                     f'<div class="q-meta">{b["xp"]:,} XP</div>{status_html(faces.get(b["id"]))}'
                     f'<div class="q-step" style="height:{height}px;background:{color};color:{"#fff" if spot == 0 else "#312E81"}">{b["rank"]}</div></div>')
    st.html(f'<div class="q-pod">{pods}</div>')
    st.html("".join(
        f'<div class="q-row {"q-me" if b["id"] == user["id"] else ""}"><b>{b["rank"]}</b>'
        f'{avatar(b["name"], faces.get(b["id"]))}<div>{esc(b["name"])}'
        f'{" - You" if b["id"] == user["id"] else ""}<div class="q-meta">{esc(b["class_name"])}</div>{status_html(faces.get(b["id"]))}</div>'
        f'<div style="text-align:right"><b>{b["xp"]:,} XP</b><div class="q-meta">{b["score"]}%</div></div></div>'
        for b in listed) or "<div></div>")


def photo_and_status(user, mine):
    ver = st.session_state.get("face_no", 0)
    with st.expander(":material/add_a_photo: Photo and status", expanded=False):
        with st.form("face"):
            upload = st.file_uploader("Profile photo", type=["png", "jpg", "jpeg", "webp"], key=f"face_{ver}")
            drop = st.checkbox("Remove my photo", key=f"facedrop_{ver}") if mine.get("photo") else False
            status = st.text_input("Status", mine.get("status", ""), max_chars=STATUS_MAX, key=f"status_{ver}",
                                   placeholder="For example: Preparing for the pharmacology test")
            st.caption("Other students and teachers can see your photo and status. Leave the status empty to remove it.")
            sent = st.form_submit_button("Save photo and status", type="primary", width="stretch")
        if sent:
            status, error = check_status(status)
            photo = "" if drop else None
            if not error and upload:
                photo, error = avatar_data(upload)
            if error:
                st.error(error)
            else:
                save_profile(user["id"], photo, status)
                st.session_state.face_no = ver + 1
                flash("Photo and status saved.")
                st.rerun()


def score_chart(marks):
    import altair as alt
    data = pd.DataFrame([{"n": n, "Score": m["score"], "Quiz": m["quiz_title"], "Date": when(m["submitted_at"])} for n, m in enumerate(marks, 1)])
    x = alt.X("n:O", title="Last quizzes, newest on the right", axis=alt.Axis(labels=False, ticks=False))
    y = alt.Y("Score:Q", title="Score %", scale=alt.Scale(domain=[0, 100]), axis=alt.Axis(values=[0, 50, 100]))
    line = alt.Chart(data).mark_line(color="#4F46E5", strokeWidth=2, point=alt.OverlayMarkDef(size=70, color="#4F46E5"))
    st.altair_chart(line.encode(x=x, y=y, tooltip=["Quiz", "Score", "Date"]).properties(height=180), width="stretch")


def profile_page(user):
    allowed = profiles_on()
    mine = get_profiles([user["id"]]).get(user["id"], {}) if allowed else {}
    st.html(f'<div class="q-mid">{avatar(user["name"], mine, "q-av q-av-big")}'
            f'<div class="q-big">{esc(user["name"])}</div>'
            f'<div class="q-meta">{facts_html(filter(None, [user["roll_no"], real_email(user), user["class_name"]]))}'
            f'</div>{status_html(mine)}</div>')
    if allowed:
        photo_and_status(user, mine)
    s = user_stats(user["id"])
    stats_row([("Total XP", f"{s['xp']:,}"), ("Quizzes", s["taken"]), ("Accuracy", f"{s['accuracy']}%"),
               ("Day streak", live_streak(user))])
    level, percent, missing = level_of(s["xp"])
    st.html(f'<div class="q-line"><span>Level {level}</span><span class="q-meta">{missing:,} XP to level {level + 1}</span></div>'
            f'<div class="q-bar"><i style="width:{percent}%"></i></div>')
    marks = rows("SELECT r.score, r.submitted_at, r.quiz_title, r.category_id, c.title AS category FROM results r "
                 "LEFT JOIN categories c ON c.id=r.category_id WHERE r.user_id=? ORDER BY r.submitted_at", user["id"])
    scores = [m["score"] for m in marks]
    if scores:
        stats_row([("Average score", f"{sum(scores) / len(scores):.0f}%"), ("Best score", f"{max(scores):g}%")])
    st.subheader("Badges")
    st.html('<div class="q-badges">' + "".join(
        f'<div class="{"" if got else "q-locked"}"><span>{icon}</span><b>{name}</b><small>{"Earned" if got else how}</small></div>'
        for icon, name, how, got in badges(s["taken"], s["xp"], live_streak(user), scores, len({m["category_id"] for m in marks}))) + "</div>")
    if len(marks) > 1:
        st.subheader("My progress")
        score_chart(marks[-15:])
    subjects = {}
    for m in marks:
        subjects.setdefault(m["category"] or "Other", []).append(m["score"])
    if subjects:
        st.subheader("My subjects")
        st.html('<div class="q-panel">' + bars(sorted(((name, sum(x) / len(x), count(len(x), "attempt")) for name, x in subjects.items()),
                                                      key=lambda x: -x[1])) + "</div>")
    st.subheader("My results")
    history = rows("SELECT id, quiz_title, score, xp, submitted_at FROM results WHERE user_id=? "
                   "ORDER BY submitted_at DESC LIMIT 20", user["id"])
    if not history:
        st.info("You have not taken a quiz yet.")
    for r in history:
        st.button(f"{md(r['quiz_title'])},  {md(format(r['score'], 'g'))}% ({md(grade(r['score']))}),  {r['xp']} XP,  "
                  f"{md(when(r['submitted_at']))}", key=f"res_{r['id']}", width="stretch",
                  on_click=go, args=("result",), kwargs={"result_id": r["id"]})
    if user["role"] == "student" and not switch("student_edit"):
        st.caption("To correct your name or class, please ask your school.")
    else:
        edit_profile(user)
    if user["pw"]:
        change_password(user)
    if user["role"] != "student":
        st.button("Open admin panel", key="cta_admin", type="primary", width="stretch",
                  on_click=lambda: st.session_state.update(student_view=False))
    st.button("Log out", width="stretch", on_click=log_out)


def edit_profile(user):
    with st.expander("Edit profile"):
        with st.form("profile"):
            name = st.text_input("Name", user["name"], max_chars=80)
            mine = split_classes(user["class_name"])
            classes = st.multiselect("Class (you can choose more than one)", class_names(mine), mine, placeholder="Choose your class")
            if st.form_submit_button("Save", type="primary"):
                name = " ".join(name.split())
                if len(name) < 2:
                    st.error("Enter your name.")
                else:
                    execute("UPDATE users SET name=?, class_name=? WHERE id=?", name, join_classes(classes), user["id"])
                    flash("Profile saved.")
                    st.rerun()


def change_password(user):
    with st.expander("Change password"):
        with st.form("password", clear_on_submit=True):
            old = st.text_input("Current password", type="password", max_chars=200)
            new = st.text_input("New password (6 or more characters)", type="password", max_chars=200)
            if st.form_submit_button("Change", type="primary"):
                if not check_pw(old, user["pw"]):
                    st.error("Current password is wrong.")
                elif len(new) < MIN_PASSWORD:
                    st.error(f"Password must be at least {MIN_PASSWORD} characters.")
                else:
                    with tx() as run:
                        run("UPDATE users SET pw=? WHERE id=?", hash_pw(new), user["id"])
                        run("DELETE FROM tokens WHERE user_id=?", user["id"])
                    st.success("Password changed.")


def bottom_nav():
    page = st.session_state.page
    with st.container(key="row_nav"):
        tabs = [(":material/home: Home", "home"), (":material/description: Quiz", "quizzes"), (":material/emoji_events: Leaderboard", "board"), (":material/person: Profile", "profile")]
        for col, (label, target) in zip(st.columns(4), tabs):
            col.button(label, key=f"nav_{target}", width="stretch", type="primary" if page == target else "secondary",
                       on_click=go, args=(target,))


# ------------------------------------------------------------------ admin panel
ICONS = ["📘", "🌍", "🔬", "➗", "📖", "🏛️", "🕌", "💻", "🧪", "⚛️", "🧬", "🧠", "📐", "📊", "🗺️", "⚖️", "💼", "🩺",
         "🎨", "🎵", "⚽", "🚀", "🏆", "✏️", "🎓"]
PAPER_EXAMPLE = """1. What is the capital of France?
a) Berlin
b) Paris
c) Rome
d) Madrid
Answer: B

2. 5 + 3 = ?
(A) 7  (B) 8  (C) 9  (D) 10
Ans: B"""


def to(page, **extra):
    st.session_state.apage = page
    for key, value in extra.items():
        st.session_state[key] = value


def page_head(title, text, urdu=""):
    st.html(f'<div class="q-page"><div><h2>{esc(title)}</h2><p>{esc(text)}</p></div>{ur(urdu) if urdu else ""}</div>')


def kpis(items):
    """A ruled strip of (name, value) numbers."""
    st.html('<div class="q-kpis">' + "".join(f'<div><span>{esc(name)}</span><b>{esc(value)}</b></div>' for name, value in items)
            + "</div>")


def confirm(label, key, action, *args):
    """A dangerous button that needs a tick first."""
    sure = st.checkbox("Yes, I am sure", key=f"sure_{key}")
    if st.button(label, key=f"do_{key}", disabled=not sure):
        action(*args)
        st.rerun()


# ---- dashboard
def admin_dashboard(user):
    boss = user["role"] == "admin"
    own = "" if boss else " AND r.quiz_id IN (SELECT id FROM quizzes WHERE created_by=?)"
    args = () if boss else (user["id"],)
    start = day_start(today())
    page_head(f"Hello, {user['name'].split()[0]}!", "Create papers, add MCQs and see how your students are doing.",
         "کنٹرول پینل — تمام کام ایک جگہ")
    mine = staff_quizzes(user)
    items = [("Active papers", sum(q["status"] == "published" for q in mine)),
             ("Attempts today",
              one("SELECT COUNT(*) AS n FROM results r WHERE r.submitted_at>=?" + own, start, *args)["n"])]
    if boss:
        items.insert(0, ("Total students", one("SELECT COUNT(*) AS n FROM users WHERE role='student'")["n"]))
        items.append(("Active users today", one("SELECT COUNT(*) AS n FROM users WHERE last_seen>=? AND "
                                                     "role='student'", start)["n"]))
    kpis(items)
    waiting = len(open_reports(user))
    if waiting:
        st.button(f":material/flag: {count(waiting, 'question')} reported by students. Check now", key="cta_reports", width="stretch",
                  on_click=to, args=("questions",), kwargs={"q_view": REPORTS})
    todo = [q for q in mine if q["status"] == "draft"]
    if todo:
        st.html(f'<div class="q-note"><div class="q-name">{count(len(todo), "draft paper")} not published yet</div>'
                f'<div class="q-body">{esc(", ".join(q["title"] for q in todo[:5]))}{" and more" if len(todo) > 5 else ""}</div></div>')
    st.subheader("Quick actions")
    with st.container(key="tabs_quick"):
        cols = st.columns(6 if boss else 3)
        cols[-1].button(":material/inventory_2: Question bank", key="quick_b", width="stretch", on_click=to, args=("questions",),
                        kwargs={"q_view": BANK})
        cols[0].button(":material/add_circle: Create a paper", key="cta_quick", type="primary", width="stretch", on_click=to, args=("create",))
        cols[1].button(":material/quiz: Add questions", key="quick_q", width="stretch", on_click=to, args=("questions",))
        if boss:
            cols[2].button(":material/folder: Add a category", key="quick_c", width="stretch", on_click=to, args=("cats",))
            cols[4].button(":material/school: Add a class", key="quick_k", width="stretch", on_click=to, args=("classes",))
            cols[3].button(":material/group: Manage users", key="quick_u", width="stretch", on_click=to, args=("users",))
    left, right = st.columns(2)
    with left, st.container(border=True, key="card_chart"):
        st.subheader("Attempts, last 14 days")
        days = [today() - timedelta(days=n) for n in range(13, -1, -1)]
        found = rows("SELECT r.submitted_at FROM results r WHERE r.submitted_at>=?" + own, day_start(days[0]), *args)
        counts = {d: 0 for d in days}
        for f in found:
            d = datetime.fromtimestamp(f["submitted_at"], TZ).date()
            if d in counts:
                counts[d] += 1
        import altair as alt
        data = pd.DataFrame({"Day": [d.strftime("%d %b") for d in days], "Attempts": list(counts.values())})
        st.altair_chart(alt.Chart(data).mark_bar(color="#4F46E5", cornerRadiusEnd=4).encode(
            x=alt.X("Day:N", sort=None, title=None, scale=alt.Scale(paddingInner=0.25), axis=alt.Axis(labelAngle=0, labelOverlap=True, ticks=False)),
            y=alt.Y("Attempts:Q", title=None, axis=alt.Axis(tickMinStep=1, tickCount=4, format="d")),
            tooltip=["Day", "Attempts"]).properties(height=260).configure(background="#FFFFFF"), width="stretch")
    with right, st.container(border=True, key="card_top"):
        st.subheader("Top categories")
        top = rows("SELECT c.title, c.icon, COUNT(*) AS attempts, AVG(r.score) AS score FROM results r "
                   "JOIN categories c ON c.id=r.category_id WHERE 1=1" + own +
                   " GROUP BY c.id, c.title, c.icon ORDER BY AVG(r.score) DESC", *args)
        st.html("".join(f'<div style="margin-bottom:12px"><div class="q-line"><span>{esc(t["icon"])} {esc(t["title"])}</span>'
                        f'<span>{float(t["score"]):.0f}%</span></div><div class="q-bar"><i style="width:'
                        f'{float(t["score"]):.0f}%"></i></div><div class="q-meta">{t["attempts"]} attempt{"" if t["attempts"] == 1 else "s"}</div></div>'
                        for t in top[:6]) or '<div class="q-meta">Average scores show here after the first attempt.</div>')
    st.subheader("Latest attempts")
    last = rows("SELECT u.id, u.name, u.class_name, r.quiz_title, r.score, r.submitted_at FROM results r JOIN users u ON u.id=r.user_id "
                "WHERE 1=1" + own + " ORDER BY r.submitted_at DESC LIMIT 6", *args)
    faces = get_profiles([r["id"] for r in last]) if profiles_on() else {}
    st.html("".join(f'<div class="q-row"><span></span>{avatar(r["name"], faces.get(r["id"]))}<div>{esc(r["name"])}'
                    f'<div class="q-meta">{facts_html([r["quiz_title"], when(r["submitted_at"])])}</div></div>'
                    f'<span>{r["score"]:g}%{grade_tag(r["score"])}</span></div>' for r in last) or '<div class="q-meta">No attempts yet.</div>')


# ---- categories
def icon_data(upload):
    """Returns (data uri, error) for an uploaded PNG, JPG or WebP."""
    data = upload.getvalue()
    if len(data) > 200_000:
        return "", "Icon must be smaller than 200 KB."
    kind = ("png" if data.startswith(b"\x89PNG") else "jpeg" if data.startswith(b"\xff\xd8") else
            "webp" if data[:4] == b"RIFF" and data[8:12] == b"WEBP" else "")
    if not kind:
        return "", "Icon must be a PNG, JPG or WebP image."
    return f"data:image/{kind};base64," + base64.b64encode(data).decode(), None


def category_form(cat, next_order=1):
    c = cat or {"id": "new", "title": "", "icon": "📘", "image": "", "sort_order": next_order, "active": 1, "classes": "", "students": ""}
    people = {u["id"]: u for u in rows("SELECT id, name, roll_no, class_name FROM users WHERE role='student' ORDER BY class_name, roll_no, name")}
    old_classes, old_students = json.loads(c["classes"] or "[]"), json.loads(c["students"] or "[]")
    with st.form(f"cat_{c['id']}", clear_on_submit=not cat):
        title = st.text_input("Category name", c["title"], max_chars=60, placeholder="For example: Computer Science")
        a, b = st.columns(2)
        icons = ICONS if c["icon"] in ICONS else [c["icon"]] + ICONS
        icon = a.selectbox("Icon", icons, index=icons.index(c["icon"]))
        order = b.number_input("Display order", 0, 999, int(c["sort_order"]))
        upload = st.file_uploader("Your own icon image (optional)", type=["png", "jpg", "jpeg", "webp"])
        drop = st.checkbox("Remove icon image") if c["image"] else False
        st.markdown("**Who can see this category and its papers?**")
        classes = st.multiselect("Classes", class_names(old_classes), old_classes, placeholder="Choose classes")
        students = st.multiselect("Single students", list(dict.fromkeys(list(people) + old_students)), old_students, placeholder="Search by name or Roll No",
                                  format_func=lambda i: " - ".join(filter(None, [people[i]["name"], people[i]["roll_no"], people[i]["class_name"]]))
                                  if i in people else "Deleted student")
        st.caption("Leave both empty to show it to every student. You can change this at any time.")
        active = st.checkbox("Show to students", bool(c["active"]))
        sent = st.form_submit_button("Save changes" if cat else ":material/add: Add category", type="primary", width="stretch")
    if not sent:
        return
    image, error = icon_data(upload) if upload else ("" if drop else c["image"], None)
    if not title.strip():
        error = "Enter a category name."
    if error:
        st.error(error)
        return
    values = (title.strip(), icon, image, int(order), int(active), json.dumps(classes) if classes else "",
              json.dumps(students) if students else "")
    if cat:
        execute("UPDATE categories SET title=?, icon=?, image=?, sort_order=?, active=?, classes=?, students=? WHERE id=?", *values, cat["id"])
        st.session_state.pop("edit_cat", None)
    else:
        execute("INSERT INTO categories(title, icon, image, sort_order, active, classes, students, id) VALUES(?,?,?,?,?,?,?,?)", *values, new_id())
    flash("Category saved." if cat else "Category added.")
    st.rerun()


def audience_text(classes, students):
    """'for Class 9, 3 single students', or '' when everyone can see it."""
    names, people = json.loads(classes or "[]"), json.loads(students or "[]")
    return "only for " + ", ".join(names + ([count(len(people), "single student")] if people else [])) if names or people else ""


def delete_category(cat_id):
    # the check is part of the delete, so a category with papers can never disappear
    gone = execute("DELETE FROM categories WHERE id=? AND id NOT IN (SELECT category_id FROM quizzes) "
                   "AND id NOT IN (SELECT category_id FROM bank)", cat_id)
    flash("Category deleted." if gone else "This category has papers or bank questions, so it was not deleted.")


def show_category(cat_id, active):
    execute("UPDATE categories SET active=? WHERE id=?", active, cat_id)
    flash("Category is visible to students." if active else "Category is hidden from students.")


def admin_categories(user):
    page_head("Categories", "Add subjects for your papers. Students see them on their home screen.")
    cats = rows("SELECT c.*, (SELECT COUNT(*) FROM quizzes q WHERE q.category_id=c.id) AS quizzes FROM categories c "
                "ORDER BY c.sort_order, c.title")
    left, right = st.columns([2, 3])
    with left:
        st.subheader("Add a new category")
        category_form(None, max([c["sort_order"] for c in cats], default=0) + 1)
    with right:
        st.subheader(f"Your categories ({len(cats)})")
        for c in cats:
            with st.container(border=True, key=f"card_cat_{c['id']}"):
                icon = f'<img src="{esc(c["image"])}" alt="">' if c["image"] else esc(c["icon"])
                state = '<span class="q-tag q-Easy">Visible</span>' if c["active"] else '<span class="q-tag q-off">Hidden</span>'
                st.html(f'<div class="q-head"><div class="q-tile">{icon}</div><div><div class="q-name">{esc(c["title"])}'
                        f'{state}</div><div class="q-meta">'
                        f'{facts_html([count(c["quizzes"], "paper"), audience_text(c["classes"], c["students"]) or "for every student"])}</div></div></div>')
                with st.container(key=f"tabs_cat_{c['id']}"):
                    x, y, z = st.columns(3)
                    editing = st.session_state.get("edit_cat") == c["id"]
                    x.button("Close" if editing else ":material/edit: Edit", key=f"ec_{c['id']}", width="stretch", on_click=to,
                             args=("cats",), kwargs={"edit_cat": None if editing else c["id"]})
                    y.button(":material/visibility_off: Hide" if c["active"] else ":material/visibility: Show", key=f"hc_{c['id']}", width="stretch",
                             on_click=show_category, args=(c["id"], 0 if c["active"] else 1))
                    with z.popover(":material/delete: Delete", width="stretch"):
                        if c["quizzes"]:
                            st.write("First delete its papers or move them to another category.")
                        else:
                            confirm("Delete category", f"cat_{c['id']}", delete_category, c["id"])
                if editing:
                    category_form(c)


# ---- create paper
PAPER_COLUMNS = ["title", "category_id", "difficulty", "test_type", "minutes", "question_count", "marks", "minus",
                 "max_attempts", "opens", "closes", "randomize", "mix_options", "classes", "watch", "pass_mark"]
NEW_PAPER = {"title": "", "category_id": "", "difficulty": "Easy", "test_type": "Daily", "minutes": 15, "question_count": 0,
             "marks": 1, "minus": 0, "max_attempts": 1, "opens": 0, "closes": 0, "randomize": 1, "mix_options": 1,
             "classes": "", "watch": 0, "pass_mark": 0}


def paper_settings(q, key, names):
    """All settings of a paper. Returns (values, new category name, error)."""
    title = st.text_input("Paper name", q["title"], max_chars=100, placeholder="For example: Biology Chapter 1 Test",
                          key=f"pt_{key}")
    a, b = st.columns(2)
    ids = list(names)
    category = a.selectbox("Category", ids, index=ids.index(q["category_id"]) if q["category_id"] in ids else 0,
                           format_func=lambda i: names.get(i, "?"), key=f"pc_{key}")
    new_category = a.text_input("New category name", max_chars=60, key=f"pn_{key}") if category == "new" else ""
    level = b.selectbox("Difficulty", LEVELS, index=LEVELS.index(q["difficulty"]), key=f"pl_{key}")
    kind = a.selectbox("Test type", TEST_TYPES, index=TEST_TYPES.index(q["test_type"]), key=f"py_{key}")
    minutes = b.number_input("Time limit (minutes)", 1, 300, int(q["minutes"]), key=f"pm_{key}")
    chosen = json.loads(q["classes"] or "[]")
    classes = st.multiselect("For which classes?", class_names(chosen), chosen, key=f"pk2_{key}", placeholder="All classes. Choose, or type a new class", accept_new_options=True,
                             help="Only students of these classes see the paper. Leave it empty for all classes. "
                                  "To add a new class, type its name and press Enter.")
    classes = tidy_classes(classes) if set(classes) - set(chosen) else classes
    more = st.expander("More settings: marks, pass mark, attempts, opening and closing time, order")
    a, b = more.columns(2)
    marks = a.number_input("Marks for a correct answer", 0.25, 100.0, float(q["marks"]), 0.25, key=f"pr_{key}")
    minus = b.number_input("Marks cut for a wrong answer (0 = off)", 0.0, 100.0, float(q["minus"]), 0.25, key=f"pg_{key}")
    show = a.number_input("Questions for each student (0 = all)", 0, MAX_ROWS, int(q["question_count"]), key=f"ps_{key}",
                          help="Example: add 100 questions and write 10 here. Each student gets a different random 10.")
    tries = b.number_input("Attempts for each student (0 = no limit)", 0, 100, int(q["max_attempts"]), key=f"pa_{key}")

    pass_mark = a.number_input("Pass mark in % (0 = off)", 0.0, 100.0, float(q["pass_mark"]), 1.0, key=f"pp_{key}", format="%g",
                               help="Example: 40. A student with 40% or more passes. Results then show Pass or Fail.")
    a, b = more.columns(2)  # a new row, so dates and times stay in line

    def day_and_time(label, stamp, clock_default, k):
        """Optional date and time -> timestamp, 0 when no date is chosen."""
        old = datetime.fromtimestamp(stamp, TZ) if stamp else None
        d = a.date_input(f"{label} date (optional)", old.date() if old else None, key=f"{k}d_{key}")
        t = b.time_input(f"{label} time", old.time() if old else clock_default, key=f"{k}t_{key}")
        return int(datetime.combine(d, t, TZ).timestamp()) if d else 0

    opens = day_and_time("Opening", q["opens"], day_time(8, 0), "po")
    closes = day_and_time("Closing", q["closes"], day_time(23, 45), "pz")
    mix = a.checkbox("Mix the question order", bool(q["randomize"]), key=f"px_{key}")
    mix_options = b.checkbox("Mix the option order", bool(q["mix_options"]), key=f"pq_{key}")
    watch = more.checkbox("Count how often a student leaves the page (students are told before they start)", bool(q["watch"]), key=f"pw_{key}")
    new_category = " ".join(new_category.split())
    error = ("Enter a paper name." if not title.strip() else
             "Enter the new category name." if category == "new" and not new_category else
             "The marks cut cannot be more than the marks for a correct answer." if minus > marks else
             "The closing time must be after the opening time." if opens and closes and closes <= opens else None)
    values = dict(zip(PAPER_COLUMNS, (title.strip(), category, level, kind, int(minutes), int(show), float(marks),
                                      float(minus), int(tries), opens, closes, int(mix), int(mix_options),
                                      json.dumps(classes) if classes else "", int(watch), float(pass_mark))))
    return values, new_category, error


def save_paper(user, values, new_category, items, publish):
    """Create the category if needed, the paper and its questions together. Returns the paper id."""
    remember_classes(json.loads(values["classes"] or "[]"))
    quiz_id = new_id()
    with tx() as run:
        if new_category:
            same = [c for c in dicts(run("SELECT id, title FROM categories")) if c["title"].casefold() == new_category.casefold()]
            values["category_id"] = same[0]["id"] if same else new_id()
            if not same:
                order = run("SELECT COALESCE(MAX(sort_order),0)+1 FROM categories").fetchone()[0]
                run("INSERT INTO categories(id, title, sort_order) VALUES(?,?,?)", values["category_id"], new_category, order)
        run(f"INSERT INTO quizzes({', '.join(PAPER_COLUMNS)}, id, status, created_by, created_at) "
            f"VALUES({','.join('?' * (len(PAPER_COLUMNS) + 4))})", *(values[c] for c in PAPER_COLUMNS), quiz_id,
            "published" if publish else "draft", user["id"], now())
        insert_questions(run, quiz_id, items)
    return quiz_id


def question_table(table, key):
    """Editable table of questions. Returns (good questions, problems)."""
    edited = st.data_editor(
        pd.DataFrame(table, columns=COLUMNS), key=key, num_rows="dynamic", hide_index=True, width="stretch",
        column_config={
            "question": st.column_config.TextColumn("Question", width="large"),
            "option_a": "Option A", "option_b": "Option B", "option_c": "Option C", "option_d": "Option D",
            "option_e": "Option E", "correct": st.column_config.SelectboxColumn("Correct", options=list(LETTERS)),
            "explanation": "Explanation (optional)"})
    good, problems = check_rows(edited[COLUMNS].values.tolist())
    if good or problems:
        st.html(f'<div><span class="q-tag q-Easy">{len(good)} ready</span>' +
                (f'<span class="q-tag q-Hard">{len(problems)} to fix</span>' if problems else "") + "</div>")
    if problems:
        st.warning("Click a cell in the table to fix these:\n\n" + "\n".join(f"- {md(p)}" for p in problems[:12]) +
                   (f"\n- and {len(problems) - 12} more" if len(problems) > 12 else ""))
    return good, problems


def bank_filters(key, with_level=True):
    """Search boxes for the bank. Returns (sql condition, its values)."""
    names = {"": "All", **{c["id"]: c["title"] for c in rows("SELECT id, title FROM categories ORDER BY sort_order, title")}}
    a, b, c = st.columns(3)
    word = a.text_input("Search words", key=f"bw_{key}").strip().lower()
    category = b.selectbox("Category", list(names), format_func=lambda i: names.get(i, "?"), key=f"bc_{key}")
    chapter = c.selectbox("Chapter", [""] + bank_chapters(category), format_func=lambda x: x or "All", key=f"bh_{key}_{category}")
    level = a.selectbox("Difficulty", ["All"] + LEVELS, key=f"bl_{key}") if with_level else "All"
    class_name = b.selectbox("Class", [""] + class_names(), format_func=lambda x: x or "All", key=f"bk_{key}",
                             help="Questions without a class are for every class, so they are shown too.")
    like = "%" + re.sub(r"([!%_])", r"!\1", word) + "%"
    return ("(?='' OR LOWER(b.question) LIKE ? ESCAPE '!') AND (?='' OR b.category_id=?) AND (?='' OR b.chapter=?) "
            "AND (?='All' OR b.difficulty=?) AND (?='' OR b.class_name IN ('', ?))",
            (word, like, category, category, chapter, chapter, level, level, class_name, class_name))


def bank_page_of(where, args, key):
    """(questions of the chosen page, number of all matches)"""
    total = one(f"SELECT COUNT(*) AS n FROM bank b WHERE {where}", *args)["n"]
    pages = max(1, -(-total // 20))
    page = st.number_input(f"Page (1 to {pages})", 1, pages, 1, key=f"bp_{key}_{pages}") if pages > 1 else 1
    return rows(f"SELECT b.*, c.title AS category, u.name AS writer FROM bank b LEFT JOIN categories c ON c.id=b.category_id "
                f"LEFT JOIN users u ON u.id=b.owner WHERE {where} ORDER BY b.created_at DESC, b.id LIMIT 20 OFFSET ?",
                *args, (page - 1) * 20), total


def bank_facts(q):
    return list(filter(None, [q["category"], q["chapter"], q["difficulty"], q["class_name"]]))


def pick_toggle(store, ids, on):
    """Put bank questions in the chosen list, or take them out."""
    have = st.session_state.get(store, [])
    st.session_state[store] = have + [i for i in ids if i not in have] if on else [i for i in have if i not in ids]


def pick_ticks(store, part, questions):
    chosen = set(st.session_state.get(store, []))
    for q in questions:
        key = f"{part}_{store}_{q['id']}"
        st.session_state[key] = q["id"] in chosen  # the chosen list decides, because a question can be in two places
        answer = json.loads(q["options"])[q["correct"]]
        st.checkbox(f"{md(q['question'][:400])}{' :material/image:' if q['image'] else ''}  \n:gray[{md(', '.join(bank_facts(q)))}. Answer: {md(answer)}]",
                    key=key, on_change=pick_toggle, args=(store, [q["id"]], q["id"] not in chosen))


def pick_by_rule(store, where, args, wanted):
    """Random questions of each difficulty that are not chosen yet."""
    have, new, missing = st.session_state.get(store, []), [], []
    for level, n in wanted.items():
        found = [x["id"] for x in rows(f"SELECT b.id FROM bank b WHERE {where} AND b.difficulty=?", *args, level) if x["id"] not in have]
        new += random.sample(found, min(n, len(found)))
        if len(found) < n:
            missing.append(f"{n - len(found)} {level}")
    pick_toggle(store, new, True)
    st.session_state[f"{store}_said"] = (f"{count(len(new), 'question')} added.", "The bank does not have enough: " + ", ".join(missing) +
                                         " missing. Add more questions, or change the filters." if missing else "")


def pick_from_bank(store):
    """Choose questions of the bank for a paper. Returns them like the other ways do."""
    ss = st.session_state
    way = st.radio("How do you want to choose?", ["Tick questions", "Use a rule"], horizontal=True, key=f"way_{store}")
    where, args = bank_filters(store, way == "Tick questions")
    if way == "Tick questions":
        found, total = bank_page_of(where, args, store)
        st.caption(f"{count(total, 'question')} found")
        if found:
            st.button("Tick all on this page", key=f"all_{store}", on_click=pick_toggle, args=(store, [q["id"] for q in found], True))
            pick_ticks(store, "tick", found)
        else:
            st.html('<div class="q-empty">No questions found. Fill the bank in Questions, Question bank.</div>')
    else:
        st.caption("Example: choose a chapter above, then write 10 Easy and 5 Hard. The app picks random questions.")
        have = {x["difficulty"]: x["n"] for x in rows(f"SELECT b.difficulty, COUNT(*) AS n FROM bank b WHERE {where} GROUP BY b.difficulty", *args)}
        wanted = {level: col.number_input(f"{level} ({have.get(level, 0)} in the bank)", 0, MAX_ROWS, 0, key=f"rule_{level}_{store}")
                  for col, level in zip(st.columns(3), LEVELS)}
        st.button("Add these questions", key=f"rule_{store}", type="primary", disabled=not any(wanted.values()), on_click=pick_by_rule,
                  args=(store, where, args, wanted))
    done, missing = ss.pop(f"{store}_said", ("", ""))
    if done:
        st.success(done)
    if missing:
        st.warning(missing)
    ids = ss.get(store, [])
    if not ids:
        return [], []
    found = {}
    for i in range(0, len(ids), 500):
        part = ids[i:i + 500]
        found.update({q["id"]: q for q in rows("SELECT b.*, c.title AS category FROM bank b LEFT JOIN categories c ON c.id=b.category_id "
                                               f"WHERE b.id IN ({','.join('?' * len(part))})", *part)})
    chosen = [found[i] for i in ids if i in found]
    with st.expander(f"Chosen questions ({len(chosen)})", expanded=way != "Tick questions"):
        st.caption("Untick a question to take it out.")
        pick_ticks(store, "keep", chosen)
    return [(q["question"], json.loads(q["options"]), q["correct"], q["explanation"], q["image"]) for q in chosen], []


def bank_labels(key, q=None):
    """Where a question belongs in the bank. Returns {category_id, chapter, difficulty, class_name}."""
    q = q or {"category_id": "", "chapter": "", "difficulty": "Easy", "class_name": ""}
    names = {c["id"]: c["title"] for c in rows("SELECT id, title FROM categories ORDER BY sort_order, title")}
    a, b = st.columns(2)
    category = a.selectbox("Category", list(names), index=list(names).index(q["category_id"]) if q["category_id"] in names else 0,
                           format_func=lambda i: names.get(i, "?"), key=f"lc_{key}")
    chapters = list(dict.fromkeys(bank_chapters() + ([q["chapter"]] if q["chapter"] else [])))
    chapter = b.selectbox("Chapter (optional)", chapters, index=chapters.index(q["chapter"]) if q["chapter"] else None,
                          placeholder="Choose, or type a new one", accept_new_options=True, key=f"lh_{key}")
    level = a.selectbox("Difficulty", LEVELS, index=LEVELS.index(q["difficulty"]), key=f"ll_{key}")
    classes = [""] + class_names([q["class_name"]] if q["class_name"] else [])
    class_name = b.selectbox("Class (optional)", classes, index=classes.index(q["class_name"]), format_func=lambda x: x or "Every class",
                             key=f"lk_{key}")
    return {"category_id": category, "chapter": tidy_chapter(chapter), "difficulty": level, "class_name": class_name}


def save_box(key):
    """The tick that also saves new questions in the bank. Returns None, or the chapter for them."""
    if st.session_state.get(f"how_{key}") == FROM_BANK:
        return None
    ver = st.session_state.get("paper_no", 0)
    if not st.checkbox("Also save these questions in the question bank", key=f"tobank_{key}_{ver}"):
        return None
    return tidy_chapter(st.selectbox("Chapter for the bank (optional)", bank_chapters(), index=None, accept_new_options=True,
                                     placeholder="Choose, or type a new one", key=f"tochapter_{key}_{ver}"))


def new_to_bank(user, quiz_id, items, chapter):
    quiz = one("SELECT category_id, difficulty, classes FROM quizzes WHERE id=?", quiz_id)
    classes = json.loads(quiz["classes"] or "[]")
    return " " + bank_message(*add_to_bank(bank_lines(items, user["id"], quiz["category_id"], chapter, quiz["difficulty"],
                                                      classes[0] if len(classes) == 1 else "")))


FROM_BANK = ":material/inventory_2: Pick from bank"


def get_questions(key, with_bank=True):
    """Upload, paste, type or pick MCQs. Returns (good questions, problems)."""
    ss = st.session_state
    ver = ss.get("paper_no", 0)
    how = st.radio("How do you want to add questions?", [":material/upload_file: Upload a file", ":material/content_paste: Paste text", ":material/table_rows: Type in a table"] +
                   ([FROM_BANK] if with_bank else []),
                   horizontal=True, key=f"how_{key}")
    if how == FROM_BANK:
        return pick_from_bank(f"picked_{key}_{ver}")
    store = f"rows_{key}_{ver}"
    if how.startswith(":material/table_rows:"):
        st.caption("Write one question in each row. Use the last empty row to add more. Options C, D and E can stay empty.")
        return question_table([[""] * 8 for _ in range(10)], f"typed_{key}_{ver}")
    if how.startswith(":material/upload_file:"):
        upload = st.file_uploader("Word (.docx), PDF, Excel (.xlsx), CSV or text file",
                                  type=["docx", "pdf", "xlsx", "csv", "txt"], key=f"file_{key}_{ver}")
        sample = pd.DataFrame([["What is 2 + 2?", "3", "4", "5", "6", "", "B", "2 + 2 = 4"]], columns=COLUMNS)
        st.download_button(":material/download: Excel/CSV template", sample.to_csv(index=False).encode("utf-8-sig"),
                           "qwizly_template.csv", "text/csv", key=f"template_{key}")
        if upload:
            data = upload.getvalue()
            mark = sha(upload.name) + hashlib.sha256(data).hexdigest()
            if ss.get(store, {}).get("mark") != mark:
                found, error = read_paper(upload.name, data)
                ss[store] = {"mark": mark, "rows": found, "error": error}
        else:
            ss.pop(store, None)
    else:
        text = st.text_area("Paste your MCQs here", height=260, max_chars=200_000, key=f"text_{key}_{ver}",
                            placeholder=PAPER_EXAMPLE)
        if text.strip():
            if ss.get(store, {}).get("mark") != sha(text):
                found = parse_paper(text)
                ss[store] = {"mark": sha(text), "rows": found,
                             "error": f"This text has {MAX_ROWS} questions or more. Please paste it in smaller parts."
                             if len(found) >= MAX_ROWS else None if found else "No MCQs were found. Please check the format shown below."}
        else:
            ss.pop(store, None)
    with st.expander("How should the paper look?"):
        st.write("Number the questions and mark the options a, b, c, d (2 to 5 options). Write the answer under each question, or an "
                 "answer key at the end like `1. B  2. C`. If an answer is missing, you can choose it in the table.")
        st.code(PAPER_EXAMPLE, language=None)
    got = ss.get(store)
    if not got:
        return [], []
    if got["error"]:
        st.error(got["error"])
        return [], []
    st.write(f"**{len(got['rows'])} questions found.** Please check them, mainly the Correct column.")
    return question_table(got["rows"], f"edit_{key}_{ver}_{got['mark'][:8]}")


def admin_create(user):
    page_head("Create a paper", "Choose the details, add your own MCQs, then publish it for students.",
         "ورڈ فائل اپ لوڈ کریں — سسٹم خود سوالات اور جواب چیک کرے گا")
    boss = user["role"] == "admin"
    ver = st.session_state.get("paper_no", 0)
    names = {c["id"]: f"{c['icon']} {c['title']}" for c in rows("SELECT * FROM categories ORDER BY sort_order, title")}
    if boss:
        names["new"] = "New category..."
    if not names:
        st.info("There are no categories yet. Please ask the admin to add one.")
        return
    with st.container(border=True, key="card_step1"):
        st.subheader("1. Paper details")
        values, new_category, setting_error = paper_settings(NEW_PAPER, ver, names)
    with st.container(border=True, key="card_step2"):
        st.subheader("2. Questions")
        good, problems = get_questions("new")
        chapter = save_box("new") if good else None
    with st.container(border=True, key="card_step3"):
        st.subheader("3. Save")
        skip = st.checkbox(f"Leave out the {len(problems)} questions that need fixing", key=f"pk_{ver}") if problems else True
        with st.container(key="tabs_save"):
            a, b = st.columns(2)
            draft = a.button(":material/save: Save as draft", width="stretch", key="save_draft")
            live = b.button(":material/publish: Publish paper", width="stretch", key="cta_publish", type="primary")
        st.caption("Students see only published papers. You can edit a draft later in Papers.")
        if not (draft or live):
            return
        show = values["question_count"]
        error = (f"Step 1: {setting_error}" if setting_error else
                 "Fix the questions in step 2, or tick the box above to leave them out." if not skip else
                 "Add at least one question in step 2 before publishing." if live and not good else
                 f"You chose {show} questions for each student, but only {len(good)} are ready."
                 if live and show > len(good) else None)
        if error:
            st.error(error)
            return
        quiz_id = save_paper(user, values, new_category, good, live)
        st.session_state.paper_no = ver + 1  # fresh empty page next time
        st.session_state.pop(f"rows_new_{ver}", None)
        note = new_to_bank(user, quiz_id, good, chapter) if chapter is not None else ""
        flash((f"Paper published with {len(good)} questions." if live else "Draft saved.") + note)
        to("papers" if good else "questions", bank_quiz=quiz_id)
        st.rerun()


# ---- papers
def quiz_form(quiz):
    names = {c["id"]: c["title"] for c in rows("SELECT id, title FROM categories ORDER BY sort_order, title")}
    with st.form(f"quiz_{quiz['id']}"):
        values, _, error = paper_settings(quiz, quiz["id"], names or {quiz["category_id"]: "?"})
        if quiz["plays"]:
            st.caption("Results already saved keep their old marks. New settings count from the next attempt.")
        sent = st.form_submit_button("Save changes", type="primary", width="stretch")
    if not sent:
        return
    if error:
        st.error(error)
        return
    remember_classes(json.loads(values["classes"] or "[]"))
    execute(f"UPDATE quizzes SET {', '.join(c + '=?' for c in PAPER_COLUMNS)} WHERE id=?",
            *(values[c] for c in PAPER_COLUMNS), quiz["id"])
    st.session_state.pop("edit_quiz", None)
    flash("Paper moved to draft: it needs more questions." if unpublish_if_short(quiz["id"]) else "Paper saved.")
    st.rerun()


def delete_quiz(quiz_id):
    with tx() as run:
        run("DELETE FROM questions WHERE quiz_id=?", quiz_id)
        run("DELETE FROM reports WHERE quiz_id=?", quiz_id)
        run("DELETE FROM quizzes WHERE id=?", quiz_id)
    flash("Paper deleted. Students keep their old results.")


def set_status(user, quiz_id, status):
    quiz = one("SELECT * FROM quizzes WHERE id=?", quiz_id)
    if not can_edit(user, quiz) or status not in ("draft", "published", "closed"):
        return
    need = max(1, quiz["question_count"])
    if status == "published" and bank_size(quiz_id) < need:
        flash(f"Add at least {need} question(s) before publishing.")
        return
    execute("UPDATE quizzes SET status=? WHERE id=?", status, quiz_id)
    flash({"published": "Paper is open for students.", "closed": "Paper closed. Students cannot start it now.",
           "draft": "Paper moved to draft."}[status])


def admin_papers(user):
    page_head("Papers", "Edit, publish, close or delete your papers.", "روزانہ، ہفتہ وار اور ماہانہ امتحان")
    st.button(":material/add_circle: Create a new paper", key="cta_new", type="primary", on_click=to, args=("create",))
    quizzes = staff_quizzes(user)
    a, b = st.columns(2)
    word = a.text_input("Search papers", placeholder="Search by paper or category").strip().lower()
    show = b.radio("Show", ["All", "Published", "Draft", "Closed"], horizontal=True)
    quizzes = [q for q in quizzes if word in f"{q['title']} {q['category']}".lower() and
               show in ("All", q["status"].capitalize())]
    if not quizzes:
        st.info("No papers here yet.")
    for q in quizzes:
        live = q["status"] == "published"
        with st.container(border=True, key=f"card_quiz_{q['id']}"):
            state = f'<span class="q-tag {"q-Easy" if live else "q-off"}">{q["status"].capitalize()}</span>'
            each = q["question_count"] or q["bank"]
            more = [q["test_type"], f"+{num(q['marks'])}" + (f" / -{num(q['minus'])}" if q["minus"] else "") + " per question",
                    count(q["max_attempts"], "attempt") + " each" if q["max_attempts"] else "no attempt limit"]
            more += [f"pass mark {num(q['pass_mark'])}%"] if q["pass_mark"] else []
            more += ["for " + ", ".join(json.loads(q["classes"]))] if q["classes"] else []
            limit = audience_text(q["cat_classes"], q["cat_students"])
            more += ["category " + limit] if limit else []
            more += ["counts leaving the page"] if q["watch"] else []
            more += ["opens " + when(q["opens"])] if q["opens"] else []
            more += ["closes " + when(q["closes"])] if q["closes"] else []
            main_facts = [q["category"] or "No category", f"{q['bank']} questions, {each} for each student",
                          f"{q['minutes']} min", count(q["plays"], "attempt") + " so far"]
            st.html(f'<div class="q-head"><div class="q-tile">{esc(q["icon"] or "📘")}</div><div><div class="q-name">'
                    f'{esc(q["title"])}{state}<span class="q-tag q-{q["difficulty"]}">{q["difficulty"]}</span></div>'
                    f'<div class="q-meta">{facts_html(main_facts)}</div>'
                    f'<div class="q-meta">{facts_html(more)}</div></div></div>')
            with st.container(key=f"tabs_quiz_{q['id']}"):
                w, x, y, v, z = st.columns(5)
                v.button(":material/content_copy: Copy", key=f"cp_{q['id']}", width="stretch", on_click=copy_paper, args=(user, q["id"]))
                w.button(":material/lock: Close" if live else ":material/lock_open: Open again" if q["status"] == "closed" else ":material/publish: Publish", key=f"pub_{q['id']}", width="stretch",
                         type="secondary" if live else "primary", on_click=set_status,
                         args=(user, q["id"], "closed" if live else "published"))
                x.button(":material/quiz: Questions", key=f"qq_{q['id']}", width="stretch", on_click=to, args=("questions",),
                         kwargs={"bank_quiz": q["id"], "q_view": PAPER})
                editing = st.session_state.get("edit_quiz") == q["id"]
                y.button("Close" if editing else ":material/edit: Edit", key=f"eq_{q['id']}", width="stretch", on_click=to,
                         args=("papers",), kwargs={"edit_quiz": None if editing else q["id"]})
                with z.popover(":material/delete: Delete", width="stretch"):
                    confirm("Delete paper", f"quiz_{q['id']}", delete_quiz, q["id"])
            if editing:
                quiz_form(q)


# ---- questions
def pick_quiz(user, key):
    quizzes = {q["id"]: q for q in staff_quizzes(user)}
    if not quizzes:
        st.info("You have no papers yet.")
        st.button(":material/add_circle: Create a paper", key="cta_first", type="primary", on_click=to, args=("create",))
        return None
    if st.session_state.get(key) not in quizzes:
        st.session_state.pop(key, None)
    picked = st.selectbox("Paper", list(quizzes), key=key,
                          format_func=lambda i: f"{quizzes[i]['title']} ({quizzes[i]['status']})" if i in quizzes else "?")
    return quizzes.get(picked)


def question_form(quiz_id, item, user=None):
    """Add or edit a question of a paper, or of the bank when quiz_id is None."""
    q = item or {"id": "new", "question": "", "options": '["","","",""]', "correct": 0, "explanation": "", "image": ""}
    options = json.loads(q["options"])
    ver = 0 if item else st.session_state.get("new_q", 0)
    key = f"{q['id']}_{ver}"
    with st.form(f"q_{q['id']}"):
        labels = bank_labels(key, item) if quiz_id is None else None
        text = st.text_area("Question", q["question"], max_chars=2000, key=f"qt_{key}")
        if q["image"]:
            st.html(picture_html(q["image"]))
        upload = st.file_uploader("Picture or diagram (optional)", type=["png", "jpg", "jpeg", "webp"], key=f"qi_{key}")
        drop = st.checkbox("Remove the picture", key=f"qd_{key}") if q["image"] else False
        cols = st.columns(2)
        filled = [cols[n % 2].text_input(f"Option {LETTERS[n]}" + (" (optional)" if n > 1 else ""),
                                         options[n] if n < len(options) else "", max_chars=500, key=f"q{n}_{key}")
                  for n in range(5)]
        right = st.radio("Correct option", list(LETTERS), index=q["correct"], horizontal=True, key=f"qc_{key}")
        why = st.text_input("Explanation (optional)", q["explanation"], max_chars=2000, key=f"qe_{key}")
        sent = st.form_submit_button("Save changes" if item else ":material/add: Add question", type="primary", width="stretch")
    if not sent:
        return
    clean, error = clean_question(text, filled, right, why)
    if error:
        st.error(f"Please check: {error}.")
        return
    image = "" if drop else q["image"]
    if upload:
        image, error = question_picture(upload)
        if error:
            st.error(error)
            return
    if labels:
        if not labels["category_id"]:
            st.error("Add a category first.")
            return
        mark = fingerprint(clean[0], clean[1], image)
        if one("SELECT id FROM bank WHERE print=? AND id<>?", mark, q["id"]):
            st.error("This question is in the bank already.")
            return
        if item:
            execute("UPDATE bank SET question=?, options=?, correct=?, explanation=?, image=?, print=?, category_id=?, chapter=?, difficulty=?, "
                    "class_name=? WHERE id=?", clean[0], json.dumps(clean[1]), clean[2], clean[3], image, mark, *labels.values(), item["id"])
        else:
            add_to_bank(bank_lines([(*clean, image)], user["id"], **labels))
    elif item:
        execute("UPDATE questions SET question=?, options=?, correct=?, explanation=?, image=? WHERE id=?",
                clean[0], json.dumps(clean[1]), clean[2], clean[3], image, item["id"])
    else:
        add_questions(quiz_id, [(*clean, image)])
    if item:
        st.session_state.pop("edit_q", None)
    else:
        st.session_state.new_q = ver + 1  # fresh empty form
    flash("Question saved.")
    st.rerun()


def delete_question(question_id, quiz_id):
    execute("DELETE FROM reports WHERE question_id=?", question_id)
    execute("DELETE FROM questions WHERE id=?", question_id)
    flash("Question deleted. The paper is now a draft: it needs more questions."
          if unpublish_if_short(quiz_id) else "Question deleted.")


PAPER, BANK, REPORTS = ":material/quiz: Questions of a paper", ":material/inventory_2: Question bank", ":material/flag: Reported by students"


def admin_questions(user):
    page_head("Questions", "The MCQs of your papers, the question bank and mistakes found by students.")
    waiting = len(open_reports(user))
    view = st.radio("View", [PAPER, BANK, REPORTS], horizontal=True, label_visibility="collapsed", key="q_view",
                    format_func=lambda v: f"{v} ({waiting})" if v == REPORTS and waiting else v)
    {PAPER: paper_questions, BANK: bank_view, REPORTS: reports_view}[view](user)


def question_html(n, item):
    """A question with its options, the right one in green."""
    return (f'<div class="q-name" style="white-space:pre-wrap">{n}. {esc(item["question"])}</div>{picture_html(item["image"])}<div class="q-two">' +
            "".join(f'<div class="q-opt {"q-good" if k == item["correct"] else ""}">{LETTERS[k]}. {esc(o)}'
                    f'{" ✓" if k == item["correct"] else ""}</div>' for k, o in enumerate(json.loads(item["options"]))) + "</div>")


def bank_view(user):
    with st.expander(":material/add: Add questions to the bank"):
        way = st.radio("Add", ["One question", "Many questions (file or paste)", "Copy from papers"], horizontal=True,
                       label_visibility="collapsed", key="bank_way")
        if way == "One question":
            question_form(None, None, user)
        elif way == "Copy from papers":
            st.write("Copy the questions of " + ("all papers" if user["role"] == "admin" else "all your papers") +
                     " into the bank. The papers do not change, and a question that is in the bank already is not saved twice.")
            st.button(":material/content_copy: Copy all questions", key="cta_copybank", type="primary", on_click=papers_to_bank, args=(user,))
        else:
            good, problems = get_questions("bankmany", with_bank=False)
            if good:
                labels = bank_labels(f"many_{st.session_state.get('paper_no', 0)}")
                if st.button(f":material/add: Save {len(good)} questions in the bank", type="primary", width="stretch", key="bank_many",
                             disabled=not labels["category_id"]):
                    flash(bank_message(*add_to_bank(bank_lines(good, user["id"], **labels))) +
                          (f" {len(problems)} were left out." if problems else ""))
                    st.session_state.paper_no = st.session_state.get("paper_no", 0) + 1
                    st.rerun()
    where, args = bank_filters("view")
    if st.checkbox("Only my questions", key="bank_mine"):
        where, args = where + " AND b.owner=?", (*args, user["id"])
    found, total = bank_page_of(where, args, "view")
    st.subheader(f"Question bank ({total:,})")
    st.caption("A paper keeps its own copy, so a change here does not change any paper or result.")
    if not found:
        st.html('<div class="q-empty">No questions found.</div>')
    for n, q in enumerate(found, 1):
        with st.container(border=True, key=f"card_bank_{q['id']}"):
            st.html(question_html(n, q) + f'<div class="q-meta" style="margin-top:8px">{facts_html(bank_facts(q) + ["by " + (q["writer"] or "Staff")])}</div>')
            if user["role"] != "admin" and q["owner"] != user["id"]:
                continue
            editing = st.session_state.get("edit_q") == q["id"]
            with st.container(key=f"tabs_bank_{q['id']}"):
                a, b = st.columns(2)
                a.button("Close" if editing else ":material/edit: Edit", key=f"eb_{q['id']}", width="stretch", on_click=to,
                         args=("questions",), kwargs={"edit_q": None if editing else q["id"]})
                with b.popover(":material/delete: Delete", width="stretch"):
                    confirm("Delete from bank", f"bank_{q['id']}", delete_from_bank, q["id"])
            if editing:
                question_form(None, q, user)


def delete_from_bank(bank_id):
    execute("DELETE FROM bank WHERE id=?", bank_id)
    flash("Question deleted from the bank. Papers keep their copy.")


# ---- mistakes reported by students
def open_reports(user):
    """Questions with open reports, the most reported first."""
    own, args = ("", ()) if user["role"] == "admin" else (" AND z.created_by=?", (user["id"],))
    found = {}
    for x in rows("SELECT r.reason, r.note, u.name AS student, q.*, z.title AS paper, z.id AS paper_id FROM reports r "
                  "JOIN questions q ON q.id=r.question_id JOIN quizzes z ON z.id=q.quiz_id LEFT JOIN users u ON u.id=r.user_id "
                  "WHERE r.status='open'" + own + " ORDER BY r.created_at", *args):
        found.setdefault(x["id"], {**x, "reports": []})["reports"].append(x)
    return sorted(found.values(), key=lambda q: -len(q["reports"]))


def close_report(question_id):
    execute("UPDATE reports SET status='closed' WHERE question_id=?", question_id)
    flash("Report closed.")


def run_mark_again(question_id):
    changed, unclear = mark_again(question_id)
    flash((f"Marked again: {count(changed, 'result')} changed." if changed else "No result had to change.") +
          (f" {count(unclear, 'result')} could not be matched, because the options are too different now." if unclear else ""))


def mark_again_box(question_id):
    with st.popover(":material/published_with_changes: Mark again", width="stretch"):
        st.write("First correct the question and save it. This then updates the marks, grade and XP of every student who had this question.")
        confirm("Mark all results again", f"again_{question_id}", run_mark_again, question_id)


def reports_view(user):
    found = open_reports(user)
    st.subheader(f"Reported questions ({len(found)})")
    if not found:
        st.html('<div class="q-empty">No open reports. Students can report a question when they review their answers.</div>')
    for q in found:
        with st.container(border=True, key=f"card_rep_{q['id']}"):
            told = "".join(f'<div class="q-body"><b>{esc(x["reason"])}</b>{": " + esc(x["note"]) if x["note"] else ""} '
                           f'<span class="q-meta">({esc(x["student"] or "Student")})</span></div>' for x in q["reports"][:10])
            st.html(f'<div class="q-meta">{esc(q["paper"])}<span class="q-tag q-Medium">{count(len(q["reports"]), "report")}</span></div>{told}'
                    f'<div style="height:10px"></div>' + question_html("Q", q))
            editing = st.session_state.get("edit_q") == q["id"]
            with st.container(key=f"tabs_rep_{q['id']}"):
                a, b, c = st.columns(3)
                a.button("Close form" if editing else ":material/edit: Edit question", key=f"er_{q['id']}", width="stretch", on_click=to,
                         args=("questions",), kwargs={"edit_q": None if editing else q["id"]})
                with b:
                    mark_again_box(q["id"])
                c.button(":material/check: Close report", key=f"cr_{q['id']}", width="stretch", on_click=close_report, args=(q["id"],))
            if editing:
                question_form(q["paper_id"], q)


def paper_questions(user):
    quiz = pick_quiz(user, "bank_quiz")
    if not quiz:
        return
    live = quiz["status"] == "published"
    st.button(":material/lock: Close this paper" if live else ":material/publish: Open this paper for students", key="cta_pub", type="primary",
              on_click=set_status, args=(user, quiz["id"], "closed" if live else "published"))
    with st.container(border=True, key="card_addq"):
        st.subheader("Add questions")
        way = st.radio("Add", ["One question", "Many questions (file or paste)"], horizontal=True,
                       label_visibility="collapsed", key="add_way")
        if way == "One question":
            question_form(quiz["id"], None)
        else:
            good, problems = get_questions("bank")
            chapter = save_box("bank") if good else None
            if good and st.button(f":material/add: Add {len(good)} questions", type="primary", width="stretch", key="add_many"):
                add_questions(quiz["id"], good)
                note = new_to_bank(user, quiz["id"], good, chapter) if chapter is not None else ""
                st.session_state.paper_no = st.session_state.get("paper_no", 0) + 1
                flash(f"{len(good)} questions added." + (f" {len(problems)} were left out." if problems else "") + note)
                st.rerun()
    bank = rows("SELECT * FROM questions WHERE quiz_id=? ORDER BY pos, id", quiz["id"])
    st.subheader(f"Questions in this paper ({len(bank)})")
    if bank:
        name = file_name(quiz["title"])
        with st.container(key="tabs_print"):
            a, b, c = st.columns(3)
            a.download_button(":material/print: Print paper", question_paper(quiz, bank, False), name + "_paper.html", "text/html", width="stretch")
            b.download_button(":material/key: Paper with answer key", question_paper(quiz, bank, True), name + "_paper_key.html", "text/html",
                              width="stretch")
            sheet = [dict(zip(COLUMNS, [q["question"], *(json.loads(q["options"]) + [""] * 5)[:5], LETTERS[q["correct"]], q["explanation"]]))
                     for q in bank]
            c.download_button(":material/download: Questions in Excel", xlsx_bytes({"Questions": sheet}), name + "_questions.xlsx", XLSX,
                              width="stretch")
        with st.popover(":material/inventory_2: Save this paper in the question bank"):
            chapter = st.selectbox("Chapter (optional)", bank_chapters(), index=None, accept_new_options=True,
                                   placeholder="Choose, or type a new one", key=f"papch_{quiz['id']}")
            if st.button("Save in the bank", key="paper_to_bank", type="primary"):
                papers_to_bank(user, quiz["id"], tidy_chapter(chapter))
                st.rerun()
    pages = max(1, -(-len(bank) // 20))
    page = st.number_input("Page", 1, pages, 1, key=f"bankpage_{quiz['id']}_{pages}") if pages > 1 else 1
    for n, item in enumerate(bank[(page - 1) * 20:page * 20], (page - 1) * 20 + 1):
        with st.container(border=True, key=f"card_q_{item['id']}"):
            st.html(question_html(n, item))
            with st.container(key=f"tabs_q_{item['id']}"):
                a, b = st.columns(2)
                editing = st.session_state.get("edit_q") == item["id"]
                a.button("Close" if editing else ":material/edit: Edit", key=f"ei_{item['id']}", width="stretch", on_click=to,
                         args=("questions",), kwargs={"edit_q": None if editing else item["id"]})
                with b.popover(":material/delete: Delete", width="stretch"):
                    confirm("Delete question", f"q_{item['id']}", delete_question, item["id"], quiz["id"])
            if editing:
                question_form(quiz["id"], item)
                if quiz["plays"]:
                    mark_again_box(item["id"])


# ---- results
def ranked(results):
    """Best attempt of each student, with rank. Equal scores share a rank."""
    results = sorted(results, key=lambda x: (-x["score"], x["submitted_at"]))
    best, tries = {}, {}
    for x in results:
        best.setdefault(x["user_id"], x)
        tries[x["user_id"]] = tries.get(x["user_id"], 0) + 1
    out = []
    for n, x in enumerate(best.values(), 1):
        rank = out[-1]["rank"] if out and out[-1]["score"] == x["score"] else n
        out.append({**x, "rank": rank, "tries": tries[x["user_id"]]})
    return out


def question_report(details):
    """How each question went over many answer sheets, hardest first."""
    stats = {}
    for sheet in details:
        for d in sheet:
            q = stats.setdefault(d.get("i") or d["q"], {"q": d["q"], "n": 0, "ok": 0, "bad": 0})
            q["n"] += 1
            q["ok"] += d["a"] == d["c"]
            q["bad"] += d["a"] is not None and d["a"] != d["c"]
    return sorted(stats.values(), key=lambda q: q["ok"] / q["n"])


def report_html(report):
    out = ""
    for q in report:
        ok, bad = round(100 * q["ok"] / q["n"]), round(100 * q["bad"] / q["n"])
        name, css = ("Easy", "Easy") if ok >= 75 else ("Moderate", "Medium") if ok >= 50 else ("Hard - teach again", "Hard")
        out += (f'<div class="q-rev"><div class="q-name">{esc(q["q"][:200])}<span class="q-tag q-{css}">{name}</span></div>'
                f'<div class="q-bar" style="margin:8px 0"><i style="width:{ok}%"></i></div><div class="q-meta">'
                + facts_html(([q["paper"]] if q.get("paper") else []) + [f"{ok}% correct", f"{bad}% wrong",
                             f"{max(0, 100 - ok - bad)}% skipped", count(q["n"], "attempt")]) + "</div></div>")
    return out


def delete_result(result_id, quiz_id):
    execute("DELETE FROM results WHERE id=? AND quiz_id=?", result_id, quiz_id)
    flash("Attempt deleted with its XP. The student can take this paper again.")


def file_name(text):
    return (re.sub(r"[^\w-]+", "_", text).strip("_") or "Qwizly")[:50]


def missing_list(quiz, missing):
    if not missing:
        st.html('<div class="q-empty">Every student of this paper has taken it.</div>')
        return
    table = [{"Roll No": x["roll_no"], "Student": x["name"], "Class": x["class_name"]} for x in missing]
    st.caption(f"{count(len(missing), 'student')} can see this paper but did not take it yet.")
    st.dataframe(pd.DataFrame(table), hide_index=True)
    st.download_button(":material/download: Download this list", xlsx_bytes({"Not taken": table}), file_name(quiz["title"]) + "_not_taken.xlsx", XLSX)


def admin_results(user):
    page_head("Results", "Ranking and answer sheets of each paper, and report cards for a whole term.", "تمام نتائج")
    view = st.radio("Results of", [":material/description: One paper", ":material/workspace_premium: Term report cards"], horizontal=True,
                    label_visibility="collapsed", key="results_of")
    if view.startswith(":material/workspace_premium:"):
        term_view(user)
        return
    quiz = pick_quiz(user, "result_quiz")
    if not quiz:
        return
    # the answer sheets are big, so they are only loaded where they are shown
    found = rows("SELECT r.id, r.user_id, r.quiz_title, r.test_type, r.score, r.marks, r.total_marks, r.correct, r.wrong, r.skipped, "
                 "r.seconds, r.away, r.pass_mark, r.submitted_at, u.name, u.roll_no, u.class_name FROM results r JOIN users u ON u.id=r.user_id "
                 "WHERE r.quiz_id=? ORDER BY r.submitted_at", quiz["id"])
    missing = [x for x in rows("SELECT id, roll_no, name, class_name FROM users WHERE role='student' AND banned=0 AND id NOT IN "
                               "(SELECT user_id FROM results WHERE quiz_id=?) ORDER BY class_name, roll_no, name", quiz["id"])
               if paper_is_for(quiz, x)]
    if not found:
        st.html('<div class="q-empty">Nobody has taken this paper yet.</div>')
        missing_list(quiz, missing)
        return
    best = ranked(found)
    kpis([("Students", len(best)), ("Attempts", len(found)),
          ("Not taken yet", len(missing)), ("Average of best scores", f"{sum(b['score'] for b in best) / len(best):.0f}%"),
          ("Best score", f"{best[0]['score']:g}%")] +
         ([("Passed", f"{sum(pass_text(b) == 'Pass' for b in best)} of {sum(b['pass_mark'] > 0 for b in best)}")]
          if any(b["pass_mark"] for b in best) else []))
    view = st.radio("View", [":material/leaderboard: Ranking", ":material/article: Answer sheets", ":material/query_stats: Question analysis",
                             ":material/person_off: Not taken"], horizontal=True,
                    label_visibility="collapsed", key="result_view")
    if view.startswith(":material/leaderboard:"):
        table = [{"Rank": b["rank"], "Roll No": b["roll_no"], "Student": b["name"], "Class": b["class_name"],
                  "Marks": b["marks"], "Total": b["total_marks"], "Percent": b["score"], "Grade": grade(b["score"]),
                  **({"Result": pass_text(b)} if any(x["pass_mark"] for x in best) else {}), "Correct": b["correct"], "Wrong": b["wrong"], "Skipped": b["skipped"], "Time": clock(b["seconds"]),
                  "Attempts": b["tries"], **({"Left page": b["away"] if b["away"] >= 0 else ""} if quiz["watch"] else {}),
                  "Submitted": when(b["submitted_at"])} for b in best]
        st.caption("Each student is ranked by the best attempt.")
        st.dataframe(pd.DataFrame(table), hide_index=True)
        st.download_button(":material/download: Download Excel", xlsx_bytes({"Results": table}), file_name(quiz["title"]) + "_results.xlsx",
                           XLSX)
    elif view.startswith(":material/query_stats:"):
        st.caption("Hardest questions first.")
        st.html(ur("مشکل سوالات سب سے پہلے"))
        st.html(report_html(question_report([json.loads(f["detail"]) for f in rows(
            "SELECT detail FROM results WHERE quiz_id=?", quiz["id"])])))
    elif view.startswith(":material/person_off:"):
        missing_list(quiz, missing)
    else:
        people = {b["user_id"]: b for b in best}
        who = st.selectbox("Student", list(people), key="sheet_user", format_func=lambda i:
                           " - ".join(filter(None, [people[i]["roll_no"], people[i]["name"]])) if i in people else "?")
        tries = [f for f in found if f["user_id"] == who]
        ids = {f["id"]: f"Attempt {n}: {f['score']:g}% on {when(f['submitted_at'])}" for n, f in enumerate(tries, 1)}
        if not ids:
            return
        chosen = st.selectbox("Attempt", list(ids), key=f"sheet_{who}", format_func=lambda i: ids.get(i, "?"))
        f = next((x for x in tries if x["id"] == chosen), tries[0])
        kpis([("Marks", f"{num(f['marks'])} / {num(f['total_marks'])}"),
              ("Grade", grade(f["score"])), *([("Result", pass_text(f))] if f["pass_mark"] else []), ("Correct", f["correct"]),
              ("Wrong", f["wrong"])] + ([("Left the page", count(f["away"], "time"))] if f["away"] >= 0 else []))
        if f["away"] > 0:
            st.caption("A call, a notification or a dark screen also counts as leaving. Talk to the student before you decide anything.")
        st.download_button(":material/print: Download result card", result_card(f, f), file_name(f["name"]) + "_result_card.html",
                           "text/html")
        with st.popover(":material/delete: Delete this attempt"):
            confirm("Delete attempt", f"result_{f['id']}", delete_result, f["id"], quiz["id"])
        st.html(review_html(json.loads(one("SELECT detail FROM results WHERE id=?", f["id"])["detail"])))


# ---- term report cards
def term_cards(term, class_name):
    """The term result of every student of a class, best first.

    A paper counts in the term in which the student took it (best attempt). A paper that was not taken counts in the term
    in which it closed, but only when it is over, and never for a student who joined after it."""
    skip, t = set(json.loads(term["skip"])), now()
    students = [u for u in rows("SELECT id, name, roll_no, class_name, created_at FROM users WHERE role='student' AND banned=0 "
                                "ORDER BY roll_no, name") if class_name in split_classes(u["class_name"])]
    done = {}
    for x in rows("SELECT r.user_id, r.quiz_id, r.test_type, r.marks, r.total_marks, r.score, r.submitted_at, c.title AS category "
                  "FROM results r LEFT JOIN categories c ON c.id=r.category_id WHERE r.submitted_at<?", term["ends"]):
        if x["quiz_id"] not in skip:
            done.setdefault(x["user_id"], {}).setdefault(x["quiz_id"], []).append(x)
    over = []
    for q in rows("SELECT q.*, c.title AS category, c.classes AS cat_classes, c.students AS cat_students, "
                  "(SELECT COUNT(*) FROM questions x WHERE x.quiz_id=q.id) AS bank FROM quizzes q "
                  "JOIN categories c ON c.id=q.category_id WHERE q.status IN ('published','closed') AND c.active=1"):
        q["day"] = q["closes"] or q["opens"] or q["created_at"]
        ended = q["status"] == "closed" or (q["closes"] and q["closes"] <= t) or term["ends"] <= t
        if q["id"] not in skip and ended and term["starts"] <= q["day"] < term["ends"] and q["bank"]:
            over.append(q)
    cards = []
    for u in students:
        types, subjects, taken, missed = {}, {}, 0, []

        def add(kind, subject, got, full):
            for part in (types.setdefault(kind, [0, 0]), subjects.setdefault(subject or "Other", [0, 0])):
                part[0], part[1] = part[0] + got, part[1] + full

        mine = done.get(u["id"], {})
        for tries in mine.values():
            tries = [x for x in tries if x["submitted_at"] >= term["starts"]]
            if tries:
                best = max(tries, key=lambda x: x["score"])
                add(best["test_type"], best["category"], best["marks"], best["total_marks"])
                taken += 1
        for q in over:
            if q["id"] not in mine and q["day"] >= u["created_at"] and paper_is_for(q, u):
                missed.append(q["title"])
                if term["missed_zero"]:
                    add(q["test_type"], q["category"], 0, (q["question_count"] or q["bank"]) * q["marks"])
        # a test type without any paper gives its share to the others
        parts = [(term[kind.lower()], got / full) for kind, (got, full) in types.items() if full]
        weight = sum(w for w, _ in parts)
        percent = round(100 * sum(w * share for w, share in parts) / weight, 1) if weight else None
        cards.append({**u, "types": types, "subjects": subjects, "taken": taken, "missed": missed, "percent": percent, "rank": None})
    cards.sort(key=lambda c: -1 if c["percent"] is None else c["percent"], reverse=True)
    for n, c in enumerate(cards, 1):
        if c["percent"] is not None:
            c["rank"] = cards[n - 2]["rank"] if n > 1 and cards[n - 2]["percent"] == c["percent"] else n
    return cards


def term_days(term):
    return f"{when(term['starts']).split(',')[0]} to {when(term['ends'] - 1).split(',')[0]}"


def term_result(term, card):
    return pass_text({"score": card["percent"], "pass_mark": term["pass_mark"]}) if card["percent"] is not None else ""


def card_html(term, card, class_name, size, remark):
    def line(name, got, full, last=""):
        return (f"<tr><td dir='auto'>{esc(name)}</td><td>{num(got)} / {num(full)}</td><td>{num(100 * got / full if full else 0)}%</td>{last}</tr>")

    lines = [("Student", card["name"]), ("Roll No", card["roll_no"]), ("Class", class_name), ("Term", f"{term['name']} ({term_days(term)})"),
             ("Papers taken", f"{card['taken']} of {card['taken'] + len(card['missed'])}")]
    body = "<h2>Term report card</h2>" + facts_table(lines)
    if card["percent"] is None:
        return body + "<p>No papers in this term yet.</p>"
    body += "<h2>Subjects</h2><table><tr><th>Subject</th><th>Marks</th><th>Percent</th><th>Grade</th></tr>" + "".join(
        line(name, *x, f"<td>{grade(100 * x[0] / x[1]) if x[1] else ''}</td>") for name, x in sorted(card["subjects"].items())) + "</table>"
    body += "<h2>Tests</h2><table><tr><th>Type</th><th>Marks</th><th>Percent</th><th>Counts</th></tr>" + "".join(
        line(kind, *card["types"][kind], f"<td>{num(term[kind.lower()])}%</td>") for kind in TEST_TYPES if kind in card["types"]) + "</table>"
    if sum(term[k.lower()] for k in card["types"]) < 100:
        body += '<p class="small">A test type without papers is not listed. Its share goes to the other types.</p>'
    if card["missed"] and term["missed_zero"]:
        body += f'<p class="small">{count(len(card["missed"]), "paper")} not taken, counted as zero.</p>'
    result = term_result(term, card)
    body += (f'<div class="sum"><div>Total<b>{card["percent"]:g}%</b></div><div>Grade<b>{grade(card["percent"])}</b></div>'
             + (f"<div>Result<b>{result}</b></div>" if result else "") + f'<div>Position<b>{card["rank"]} of {size}</b></div></div>')
    return body + f'<div class="note" dir="auto"><b>Teacher&#39;s remark:</b> {esc(remark)}</div>'


def term_form(term=None):
    old = term or {"id": "new", "name": "", "starts": 0, "ends": 0, "daily": 20, "weekly": 30, "monthly": 50, "missed_zero": 1, "pass_mark": 50,
                   "skip": json.dumps([x["id"] for x in rows("SELECT id FROM quizzes WHERE created_by='system'")])}
    key = f"{old['id']}_{st.session_state.get('term_no', 0)}"
    papers = {q["id"]: q["title"] for q in rows("SELECT id, title FROM quizzes ORDER BY created_at DESC")}
    with st.form(f"term_{key}"):
        name = st.text_input("Term name", old["name"], max_chars=60, placeholder="For example: First Term 2027", key=f"tn_{key}")
        a, b = st.columns(2)
        first = a.date_input("First day", datetime.fromtimestamp(old["starts"], TZ).date() if term else today().replace(day=1), key=f"ts_{key}")
        last = b.date_input("Last day", datetime.fromtimestamp(old["ends"] - 1, TZ).date() if term else today() + timedelta(days=90), key=f"te_{key}")
        st.markdown("**How much does each test type count?** Together they must be 100%.")
        shares = [col.number_input(f"{kind} %", 0.0, 100.0, float(old[kind.lower()]), 5.0, format="%g", key=f"tw_{kind}_{key}")
                  for col, kind in zip(st.columns(3), TEST_TYPES)]
        pass_mark = st.number_input("Pass mark in % (0 = off)", 0.0, 100.0, float(old["pass_mark"]), 1.0, format="%g", key=f"tp_{key}")
        zero = st.checkbox("A missed paper counts as zero", bool(old["missed_zero"]), key=f"tz_{key}",
                           help="A paper is missed when it is over and the student did not take it. Papers from before the student joined do not count.")
        chosen = json.loads(old["skip"])
        skip = st.multiselect("Papers that do not count", list(papers) + [i for i in chosen if i not in papers], chosen, key=f"tk_{key}",
                              format_func=lambda i: papers.get(i, "Deleted paper"), placeholder="For example: practice papers")
        sent = st.form_submit_button("Save changes" if term else ":material/add: Add term", type="primary", width="stretch")
    if not sent:
        return
    error = ("Write a term name." if not name.strip() else "The last day must be after the first day." if last <= first else
             f"The three numbers make {num(sum(shares))}%. They must make 100%." if abs(sum(shares) - 100) > 0.001 else None)
    if error:
        st.error(error)
        return
    values = (name.strip(), day_start(first), day_start(last + timedelta(days=1)), *shares, int(zero), pass_mark, json.dumps(skip))
    if term:
        execute("UPDATE terms SET name=?, starts=?, ends=?, daily=?, weekly=?, monthly=?, missed_zero=?, pass_mark=?, skip=? WHERE id=?",
                *values, term["id"])
    else:
        execute("INSERT INTO terms(name, starts, ends, daily, weekly, monthly, missed_zero, pass_mark, skip, id) VALUES(?,?,?,?,?,?,?,?,?,?)",
                *values, new_id())
    st.session_state.term_no = st.session_state.get("term_no", 0) + 1
    flash("Term saved.")
    st.rerun()


def delete_term(term_id):
    with tx() as run:
        run("DELETE FROM remarks WHERE term_id=?", term_id)
        run("DELETE FROM terms WHERE id=?", term_id)
    flash("Term deleted. Papers and results are not changed.")


def term_view(user):
    boss = user["role"] == "admin"
    terms = {t["id"]: t for t in rows("SELECT * FROM terms ORDER BY starts DESC, name")}
    if boss:
        with st.expander(":material/add: Add a term", expanded=not terms):
            term_form()
    if not terms:
        if not boss:
            st.html('<div class="q-empty">There is no term yet. The admin can add one.</div>')
        return
    # a teacher sees the classes the admin has given to this teacher
    classes = [c for c, n in class_counts().items() if c and n] if boss else split_classes(user["class_name"])
    if not classes:
        st.html(f'<div class="q-empty">{"No class has students yet." if boss else "You have no class yet. The admin can add your classes in Users."}</div>')
        return
    a, b = st.columns(2)
    term = terms[a.selectbox("Term", list(terms), format_func=lambda i: terms[i]["name"] if i in terms else "?", key="term_pick")]
    class_name = b.selectbox("Class", classes, key="term_class")
    if boss:
        with st.expander(":material/edit: Change or delete this term"):
            term_form(term)
            confirm("Delete term", f"term_{term['id']}", delete_term, term["id"])
    cards = term_cards(term, class_name)
    st.caption(f"{term_days(term)}. " + ", ".join(f"{k} {num(term[k.lower()])}%" for k in TEST_TYPES) + ". A missed paper " +
               ("counts as zero." if term["missed_zero"] else "is left out.") + ("" if term["ends"] <= now() else " This term is still running, so totals can change."))
    if not cards:
        st.html('<div class="q-empty">This class has no students.</div>')
        return
    marked = [c for c in cards if c["percent"] is not None]
    if marked:
        kpis([("Students", len(cards)), ("Class average", f"{sum(c['percent'] for c in marked) / len(marked):.0f}%"), ("Best", f"{marked[0]['percent']:g}%")] +
             ([("Passed", f"{sum(term_result(term, c) == 'Pass' for c in marked)} of {len(marked)}")] if term["pass_mark"] else []))
    notes = {x["user_id"]: x["remark"] for x in rows("SELECT user_id, remark FROM remarks WHERE term_id=?", term["id"])}
    table = [{"Position": c["rank"], "Roll No": c["roll_no"], "Student": c["name"],
              **{f"{k} %": round(100 * c["types"][k][0] / c["types"][k][1], 1) if c["types"].get(k, (0, 0))[1] else None for k in TEST_TYPES},
              "Taken": c["taken"], "Missed": len(c["missed"]), "Total %": c["percent"], "Grade": grade(c["percent"]) if c["percent"] is not None else "",
              **({"Result": term_result(term, c)} if term["pass_mark"] else {}), "Remark": notes.get(c["id"], "")} for c in cards]
    st.dataframe(pd.DataFrame(table), hide_index=True)
    name = file_name(f"{term['name']}_{class_name}")
    pages = {c["id"]: card_html(term, c, class_name, len(marked), notes.get(c["id"], "")) for c in sorted(cards, key=lambda c: (c["roll_no"], c["name"]))}
    with st.container(key="tabs_term"):
        a, b = st.columns(2)
        a.download_button(f":material/print: All report cards ({len(cards)})", print_pages("Term report cards", list(pages.values())),
                          name + "_report_cards.html", "text/html", type="primary", width="stretch")
        b.download_button(":material/download: Download Excel", xlsx_bytes({"Term result": table}), name + ".xlsx", XLSX, width="stretch")
    st.subheader("One student")
    people = {c["id"]: c for c in cards}
    who = st.selectbox("Student", list(people), key=f"term_who_{class_name}", format_func=lambda i:
                       " - ".join(filter(None, [people[i]["roll_no"], people[i]["name"]])) if i in people else "?")
    if who not in people:
        return
    if people[who]["missed"]:
        st.caption("Not taken: " + md(", ".join(people[who]["missed"])))
    with st.form(f"remark_{term['id']}_{who}"):
        remark = st.text_input("Teacher's remark (it is printed on the card)", notes.get(who, ""), max_chars=200, key=f"rk_{term['id']}_{who}")
        if st.form_submit_button("Save remark", type="primary"):
            execute("INSERT INTO remarks(term_id, user_id, remark) VALUES(?,?,?) ON CONFLICT(term_id, user_id) DO UPDATE SET remark=excluded.remark",
                    term["id"], who, remark.strip())
            flash("Remark saved.")
            st.rerun()
    st.download_button(":material/print: Report card of this student", print_page("Term report card", pages[who]),
                       file_name(people[who]["name"]) + "_term_card.html", "text/html")


# ---- analytics
def year_record(user, year):
    """Two Excel sheets: totals for each student, and every counted paper."""
    own = "" if user["role"] == "admin" else " AND r.quiz_id IN (SELECT id FROM quizzes WHERE created_by=?)"
    args = () if user["role"] == "admin" else (user["id"],)
    first, last = (int(datetime(y, 1, 1, tzinfo=TZ).timestamp()) for y in (year, year + 1))
    found = rows("SELECT r.user_id, r.quiz_id, r.quiz_title, r.test_type, r.score, r.marks, r.total_marks, r.submitted_at "
                 "FROM results r WHERE r.submitted_at>=? AND r.submitted_at<?" + own, first, last, *args)
    best = {}
    for x in found:
        key = x["user_id"], x["quiz_id"]
        if key not in best or x["score"] > best[key]["score"]:
            best[key] = x
    totals, papers = [], []
    students = rows("SELECT id, name, roll_no, class_name FROM users WHERE role='student' ORDER BY class_name, roll_no, name")
    for u in students:
        mine = [x for x in best.values() if x["user_id"] == u["id"]]
        if not mine and user["role"] != "admin":
            continue
        who = {"Roll No": u["roll_no"], "Student": u["name"], "Class": u["class_name"]}
        line = {**who, "Papers taken": len(mine)}
        for kind in TEST_TYPES:
            line[f"{kind} marks"] = round(sum(x["marks"] for x in mine if x["test_type"] == kind), 2)
            line[f"{kind} total"] = round(sum(x["total_marks"] for x in mine if x["test_type"] == kind), 2)
        got, full = round(sum(x["marks"] for x in mine), 2), round(sum(x["total_marks"] for x in mine), 2)
        percent = round(100 * got / full, 1) if full else 0
        totals.append({**line, "Grand marks": got, "Grand total": full, "Percent": percent,
                       "Grade": grade(percent) if full else ""})
        papers += [{**who, "Paper": x["quiz_title"], "Type": x["test_type"], "Marks": x["marks"], "Total": x["total_marks"],
                    "Percent": x["score"], "Grade": grade(x["score"]), "Submitted": when(x["submitted_at"])}
                   for x in sorted(mine, key=lambda x: x["submitted_at"])]
    return xlsx_bytes({"Yearly Record": totals, "Per Paper Detail": papers})


def bars(items):
    return "".join(f'<div style="margin-bottom:12px"><div class="q-line"><span>{esc(name)}</span><span>{value:.0f}%</span></div>'
                   f'<div class="q-bar"><i style="width:{value:.0f}%"></i></div><div class="q-meta">{esc(note)}</div></div>'
                   for name, value, note in items) or '<div class="q-meta">No attempts yet.</div>'


def admin_analytics(user):
    page_head("Analytics", "Classes, top students, papers and the questions to teach again.", "مکمل رپورٹ")
    own = "" if user["role"] == "admin" else " AND r.quiz_id IN (SELECT id FROM quizzes WHERE created_by=?)"
    args = () if user["role"] == "admin" else (user["id"],)
    left, right = st.columns(2)
    with left, st.container(border=True, key="card_classes"):
        st.subheader("Classes")
        groups = {}
        for f in rows("SELECT u.id, u.class_name, COUNT(*) AS n, SUM(r.score) AS total FROM results r "
                      "JOIN users u ON u.id=r.user_id WHERE u.role='student'" + own + " GROUP BY u.id, u.class_name", *args):
            for c in split_classes(f["class_name"]) or ["No class"]:  # a student of two classes counts in both
                g = groups.setdefault(c, {"people": 0, "n": 0, "total": 0})
                g["people"], g["n"], g["total"] = g["people"] + 1, g["n"] + f["n"], g["total"] + float(f["total"])
        st.html(bars(sorted(((c, g["total"] / g["n"], f"{count(g['people'], 'student')}, {count(g['n'], 'attempt')}")
                             for c, g in groups.items()), key=lambda x: -x[1])))
    with right, st.container(border=True, key="card_students"):
        st.subheader("Top students")
        found = rows("SELECT u.name, u.roll_no, u.class_name, COUNT(*) AS n, AVG(r.score) AS score FROM results r "
                     "JOIN users u ON u.id=r.user_id WHERE u.role='student'" + own +
                     " GROUP BY u.id, u.name, u.roll_no, u.class_name ORDER BY AVG(r.score) DESC, COUNT(*) DESC LIMIT 10", *args)
        st.html(bars([(f"{i}. {f['name']}", float(f["score"]),
                       ", ".join(filter(None, [f["roll_no"], f["class_name"], count(f["n"], "attempt")])))
                      for i, f in enumerate(found, 1)]))
    st.subheader("Papers")
    found = rows("SELECT r.quiz_title, r.test_type, COUNT(*) AS n, AVG(r.score) AS score, MAX(r.score) AS best, "
                 "MIN(r.score) AS low FROM results r WHERE 1=1" + own + " GROUP BY r.quiz_id, r.quiz_title, r.test_type "
                 "ORDER BY MAX(r.submitted_at) DESC", *args)
    if found:
        st.dataframe(pd.DataFrame([{"Paper": f["quiz_title"], "Type": f["test_type"], "Attempts": f["n"],
                                    "Average %": round(float(f["score"]), 1), "Best %": f["best"], "Lowest %": f["low"]}
                                   for f in found]), hide_index=True)
    st.subheader("Hard questions")
    st.caption("Less than half of the answers were correct (from the latest 1,000 attempts). Good for a revision class.")
    sheets = {}
    for f in rows("SELECT r.quiz_title, r.detail FROM results r WHERE 1=1" + own + " ORDER BY r.submitted_at DESC LIMIT 1000",
                  *args):
        sheets.setdefault(f["quiz_title"], []).append(json.loads(f["detail"]))
    hard = [{**q, "paper": paper} for paper, details in sheets.items() for q in question_report(details)
            if q["n"] >= 2 and q["ok"] / q["n"] < 0.5]
    st.html(report_html(sorted(hard, key=lambda q: q["ok"] / q["n"])[:10]) or
            '<div class="q-meta">Nothing below 50%. Good sign!</div>')
    with st.container(border=True, key="card_year"):
        st.subheader("Yearly record")
        st.caption("Daily, weekly and monthly totals for each student. The best attempt of each paper is counted.")
        oldest = one("SELECT MIN(submitted_at) AS t FROM results")["t"]
        first = datetime.fromtimestamp(oldest, TZ).year if oldest else today().year
        year = st.selectbox("Year", list(range(today().year, first - 1, -1)))
        if st.button("Prepare Excel file", key="make_year"):
            st.session_state.year_file = (year, year_record(user, year))
        if st.session_state.get("year_file", (0,))[0] == year:
            st.download_button(":material/download: Download yearly record", st.session_state.year_file[1], f"Qwizly_record_{year}.xlsx",
                               XLSX, key="get_year")


# ---- users
def reset_weekly():
    execute("INSERT INTO settings(k, v) VALUES('weekly_reset', ?) ON CONFLICT(k) DO UPDATE SET v=excluded.v", str(now()))
    flash("Weekly leaderboard was reset. Total XP is not changed.")


def delete_user(uid, admin_id):
    with tx() as run:
        for table in ("results", "attempts", "tokens", "profiles", "reports", "remarks"):
            run(f"DELETE FROM {table} WHERE user_id=?", uid)
        run("UPDATE quizzes SET created_by=? WHERE created_by=?", admin_id, uid)
        run("UPDATE bank SET owner=? WHERE owner=?", admin_id, uid)
        run("DELETE FROM users WHERE id=?", uid)
    flash("User deleted.")


def set_role(uid, role):
    with tx() as run:
        run("UPDATE users SET role=? WHERE id=?", role, uid)
        fill_roll_numbers(run)
    flash("Role changed.")


def toggle_ban(uid, banned):
    execute("UPDATE users SET banned=? WHERE id=?", banned, uid)
    flash("User blocked." if banned else "User can log in again.")


STUDENT_COLUMNS = ["roll_no", "name", "class_name", "password", "email"]
STUDENT_HEADS = {"roll_no": ["rollno", "rollnumber", "roll", "id", "studentid"], "name": ["name", "studentname", "fullname"],
                 "class_name": ["classname", "class", "section"], "password": ["password", "pass"],
                 "email": ["email", "emailaddress"]}


def read_students(name, data):
    """Read a class list. Returns (list of students, problems)."""
    try:
        if name.lower().endswith(".xlsx"):
            df = pd.read_excel(io.BytesIO(data), dtype=str, keep_default_na=False)
        else:
            df = pd.read_csv(io.StringIO(plain_text(data)), dtype=str, keep_default_na=False)
    except Exception:
        return [], ["The file could not be read. Please use the template."]
    where = {re.sub(r"[^a-z]", "", str(c).lower()): c for c in df.columns}
    cols = {key: next((where[h] for h in heads if h in where), None) for key, heads in STUDENT_HEADS.items()}
    if not cols["name"]:
        return [], ["The first row must have the heading name. Please use the template."]
    good, problems, known = [], [], class_names()
    for n, line in enumerate(df.fillna("").to_dict("records"), 2):
        x = {k: " ".join(str(line[c]).split()) if c else "" for k, c in cols.items()}
        if not any(x.values()):
            continue
        x["email"] = x["email"].lower()
        x["class_name"] = join_classes(tidy_classes(re.split(r"[,،;|]", x["class_name"]), known))
        error = check_person(x["name"], x["email"], x["roll_no"])
        if not error and x["password"] and len(x["password"]) < MIN_PASSWORD:
            error = f"Password must be at least {MIN_PASSWORD} characters."
        problems.append(f"Row {n}: {error}") if error else good.append({**x, "row": n})
    return good, problems


def import_students(people):
    """Add many students at once. Returns (added, problems). Existing accounts are never changed."""
    letters = "abcdefghjkmnpqrstuvwxyz23456789"
    ready = []
    for x in people:
        password = x["password"] or "".join(pysecrets.choice(letters) for _ in range(8))
        ready.append((x, password, hash_pw(password)))
    added, problems = [], []
    boss = str(secret("ADMIN_EMAIL")).strip().lower()
    with tx() as run:
        # without a Roll No or email in the list, the same list uploaded twice would add everybody twice
        have = {(x[0].casefold(), x[1].casefold()) for x in run("SELECT name, class_name FROM users WHERE role='student'").fetchall()}
        rolls = iter(new_rolls(run, "student", sum(not x["roll_no"] for x in people), [x["roll_no"] for x in people]))
        for x, password, hashed in ready:
            uid, who = new_id(), (x["name"].casefold(), x["class_name"].casefold())
            if not x["roll_no"] and not x["email"] and who in have:
                problems.append(f"Row {x['row']}: {x['name']} is in this class already. Write a roll_no if this is another student")
                continue
            have.add(who)
            label = x["roll_no"] or x["email"]
            x["roll_no"] = x["roll_no"] or next(rolls)
            if x["email"] and x["email"] == boss or not run(
                    "INSERT INTO users(id, name, email, roll_no, class_name, pw, created_at) VALUES(?,?,?,?,?,?,?) "
                    "ON CONFLICT DO NOTHING", uid, x["name"], x["email"] or "#" + uid, x["roll_no"], x["class_name"], hashed,
                    now()).rowcount:
                problems.append(f"Row {x['row']}: {label} already has an account")
            else:
                added.append({"Roll No": x["roll_no"], "Name": x["name"], "Class": x["class_name"], "Email": x["email"],
                              "Password": password})
    return added, problems


def add_person_form(role):
    """Add one student or one teacher."""
    ss = st.session_state
    word = "Teacher ID" if role == "teacher" else "Roll No"
    if ss.get("added"):
        st.success(ss.pop("added"))
    ver = ss.get("student_no", 0)
    key = f"{role}_{ver}"
    with st.form(f"add_{role}"):
        a, b = st.columns(2)
        name = a.text_input("Name", max_chars=80, key=f"sn_{key}")
        roll = b.text_input(f"{word} (leave empty for an automatic number)", max_chars=40, key=f"sr_{key}",
                            placeholder=f"Automatic, like {ROLL_PREFIX[role]}-101")
        classes = a.multiselect("Classes (one or more)", class_names(), placeholder="Choose, or type a new class", accept_new_options=True,
                                key=f"sc_{key}")
        email = b.text_input("Email (optional)", max_chars=200, key=f"se_{key}")
        password = a.text_input("Password (6 or more characters)", max_chars=200, key=f"sp_{key}")
        sent = st.form_submit_button(f":material/add: Add {role}", type="primary", width="stretch")
    if role == "teacher":
        st.caption("A teacher logs in on the same page as students, and can create papers, see the results of these papers and post notices.")
    if sent:
        classes = tidy_classes(classes)
        uid, error = sign_up(name, email, password, join_classes(classes), roll, role)
        if error:
            st.error(error.replace(" Please log in.", "").replace("Roll No", word))
        else:
            remember_classes(classes)
            ss.student_no = ver + 1
            ss.added = f"{md(name)} was added. {word}: **{md(one('SELECT roll_no FROM users WHERE id=?', uid)['roll_no'])}**"
            st.rerun()


def import_form():
    ss = st.session_state
    st.write("Upload an Excel or CSV list. Only `name` is needed. If `roll_no` is empty, the student gets an automatic number. "
             "If `password` is empty, a random one is made and you can download it here. "
             "For more than one class, put a comma between them: `10th-A, Entry Test`.")
    sample = [{"roll_no": "", "name": "Student One", "class_name": "10th-A", "password": "", "email": ""},
              {"roll_no": "", "name": "Student Two", "class_name": "10th-A, Entry Test", "password": "", "email": ""}]
    st.download_button(":material/download: Download template", xlsx_bytes({"Students": sample}), "students_template.xlsx", XLSX)
    ver = ss.get("list_no", 0)
    upload = st.file_uploader("Student list", type=["xlsx", "csv"], key=f"list_{ver}")
    if upload:
        good, problems = read_students(upload.name, upload.getvalue())
        if problems:
            st.warning("These rows will be left out:\n\n" + "\n".join(f"- {md(p)}" for p in problems[:15]))
        if good:
            st.dataframe(pd.DataFrame(good)[["roll_no", "name", "class_name", "email"]], hide_index=True)
            if st.button(f"Add {len(good)} students", type="primary", width="stretch", key="do_import"):
                with st.spinner("Adding students..."):
                    ss.import_report = import_students(good)
                    remember_classes(dict.fromkeys(c for x in good for c in split_classes(x["class_name"])))
                ss.list_no = ver + 1
                st.rerun()
    if ss.get("import_report"):
        added, problems = ss.import_report
        st.success(f"{len(added)} students added." + (f" {len(problems)} left out." if problems else ""))
        if problems:
            st.warning("\n".join(f"- {md(p)}" for p in problems[:15]))
        if added:
            st.download_button(":material/download: Download login list (Roll No and password)", xlsx_bytes({"Logins": added}),
                               "student_logins.xlsx", XLSX, key="logins")
            st.caption("Download it now. Passwords cannot be seen again later.")


def rename_class(old, new):
    """Changes the name everywhere: list, people, papers, categories and notices."""
    new = clean_class(new)
    if not new or new == old:
        flash("Write a new name first.")
        return
    if new.casefold() != old.casefold() and new.casefold() in {c.casefold() for c in class_names()}:
        flash("This class exists already. To join two classes, use Move students.")
        return
    names = [new if c == old else c for c in saved_classes()]
    save_classes(names if new in names else names + [new])
    with tx() as run:
        replace_class(run, old, new)
        run("UPDATE notices SET class_name=? WHERE class_name=?", new, old)
        run("UPDATE bank SET class_name=? WHERE class_name=?", new, old)
        for table in ("quizzes", "categories"):
            for x in dicts(run(f"SELECT id, classes FROM {table} WHERE classes<>''")):
                classes = json.loads(x["classes"])
                if old in classes:
                    run(f"UPDATE {table} SET classes=? WHERE id=?", json.dumps([new if c == old else c for c in classes]), x["id"])
    flash(f"{old} is now {new}.")


def delete_class(name):
    # looked up again here, because a student may have joined since the page was drawn
    if any(name in split_classes(x["class_name"]) for x in rows("SELECT DISTINCT class_name FROM users")):
        flash("This class has students or teachers, so it was not deleted.")
    elif any(name in json.loads(x["classes"]) for x in rows("SELECT classes FROM quizzes WHERE classes<>'' UNION ALL "
                                                           "SELECT classes FROM categories WHERE classes<>''")):
        flash("A paper or category is made for this class, so it was not deleted.")
    else:
        save_classes([c for c in saved_classes() if c != name])
        execute("UPDATE bank SET class_name='' WHERE class_name=?", name)
        flash("Class deleted.")


def admin_classes(user):
    page_head("Classes", "Add your classes and sections. Students choose from this list when they sign up.", "کلاسیں شامل کریں")
    left, right = st.columns([2, 3])
    with left:
        st.subheader("Add a class")
        with st.form("add_class", clear_on_submit=True):
            typed = st.text_input("Class name", max_chars=200, placeholder="For example: 10th-A",
                                  help="To add many classes at once, put a comma between them.")
            sent = st.form_submit_button(":material/add: Add class", type="primary", width="stretch")
        if sent:
            have = {c.casefold() for c in class_names()}
            names = list(dict.fromkeys(filter(None, map(clean_class, re.split("[,،]", typed)))))
            new = [n for n in names if n.casefold() not in have]
            if new:
                remember_classes(new)
                flash("Added: " + ", ".join(new))
                st.rerun()
            st.error("This class is in the list already." if names else "Write a class name.")
        with st.expander("Move students to another class"):
            move_class_form()
    with right:
        names = class_names()
        students = class_counts()
        st.subheader(f"Your classes ({len(names)})")
        for name in names:
            key = sha(name)[:12]
            with st.container(border=True, key=f"card_class_{key}"), st.container(key=f"row_class_{key}"):
                a, b, c = st.columns(3)
                a.html(f'<div class="q-name">{esc(name)}</div><div class="q-meta">{count(students.get(name, 0), "student")}</div>')
                with b.popover(":material/edit: Edit", width="stretch"):
                    new = st.text_input("New name", name, max_chars=60, key=f"cn_{key}")
                    if st.button("Save name", key=f"cs_{key}", type="primary"):
                        rename_class(name, new)
                        st.rerun()
                with c.popover(":material/delete: Delete", width="stretch"):
                    if students.get(name):
                        st.write("This class has students. Move them to another class first.")
                    else:
                        confirm("Delete class", f"class_{key}", delete_class, name)


def move_class_form():
    """For a new school year, or to correct the name of a class."""
    st.write("Move all students of one class to another class, for example at the start of a new year. Results do not change.")
    have = class_counts()
    if not have:
        st.info("There are no students yet.")
        return
    with st.form("move_class"):
        a, b = st.columns(2)
        old = a.selectbox("From", list(have), format_func=lambda c: f"{c or 'No class'} ({count(have.get(c, 0), 'student')})")
        new = b.selectbox("To", class_names(), index=None, placeholder="Choose, or type a new class", accept_new_options=True)
        keep = st.checkbox("Also keep them in the old class", help="Use this to add a whole class to a second class, like Entry Test.")
        st.caption("Start with the highest class, so two classes do not get mixed.")
        sure = st.checkbox("Yes, I am sure")
        sent = st.form_submit_button("Move class", type="primary", width="stretch")
    if sent:
        new = "".join(tidy_classes([new]))
        if not new or not sure:
            st.error("Choose the new class and tick the box.")
            return
        remember_classes([new])
        with tx() as run:
            moved = replace_class(run, old, new, only_students=True, keep=keep)
        flash(f"{count(moved, 'student')} {'added' if keep else 'moved'} to {new}.")
        st.rerun()


def clear_face(uid, part):
    save_profile(uid, **{part: ""})
    flash("Photo removed." if part == "photo" else "Status removed.")


def edit_user_form(u):
    with st.form(f"user_{u['id']}"):
        a, b = st.columns(2)
        name = a.text_input("Name", u["name"], max_chars=80, key=f"un_{u['id']}")
        roll = b.text_input("Teacher ID" if u["role"] == "teacher" else "Roll No", u["roll_no"], max_chars=40, key=f"ur_{u['id']}",
                            help="If you empty this box, a new automatic number is given." if u["role"] in ROLL_PREFIX else None)
        mine = split_classes(u["class_name"])
        classes = a.multiselect("Classes (one or more)", class_names(mine), mine, placeholder="Choose, or type a new class",
                                accept_new_options=True, key=f"uc_{u['id']}")
        email = b.text_input("Email", real_email(u), max_chars=200, key=f"ue_{u['id']}")
        password = a.text_input("New password (leave empty to keep the old one)", type="password", max_chars=200,
                                key=f"up_{u['id']}_{st.session_state.get('pw_no', 0)}")
        sent = st.form_submit_button("Save changes", type="primary", width="stretch")
    if not sent:
        return
    name, roll, email = " ".join(name.split()), roll.strip(), email.strip().lower()
    classes = tidy_classes(classes)
    error = check_person(name, email, roll)
    if not error and not roll and not email and u["role"] not in ROLL_PREFIX:
        error = "Enter a Roll No or an email."
    if not error and password and len(password) < MIN_PASSWORD:
        error = f"Password must be at least {MIN_PASSWORD} characters."
    if not error and one("SELECT id FROM users WHERE id<>? AND (email=? OR (roll_no<>'' AND LOWER(roll_no)=?))",
                         u["id"], email or "#", roll.lower()):
        error = "Another account already uses this Roll No or email."
    if error:
        st.error(error)
        return
    with tx() as run:
        roll = roll or (new_rolls(run, u["role"])[0] if u["role"] in ROLL_PREFIX else "")
        # a changed email must be proved again before Google login can use this account's password
        run("UPDATE users SET name=?, roll_no=?, class_name=?, email=?, verified=CASE WHEN email=? THEN verified ELSE 0 END "
            "WHERE id=?", name, roll, join_classes(classes), email or "#" + u["id"], email or "#" + u["id"], u["id"])
        if password:
            run("UPDATE users SET pw=?, fails=0, locked_until=0 WHERE id=?", hash_pw(password), u["id"])
            run("DELETE FROM tokens WHERE user_id=?", u["id"])
    remember_classes(classes)
    st.session_state.pw_no = st.session_state.get("pw_no", 0) + 1
    flash("User saved." + (" Password changed." if password else ""))
    st.rerun()


def admin_users(user):
    page_head("Users", "Add students, import a class list, make teachers and manage accounts.",
         "طلباء کے اکاؤنٹس بنائیں، ترمیم کریں یا حذف کریں")
    view = st.radio("Users", [":material/group: All users", ":material/co_present: Teachers", ":material/add: Add student", ":material/person_add: Add teacher", ":material/upload: Import class list", ":material/restart_alt: Weekly reset"], horizontal=True,
                    label_visibility="collapsed", key="users_view")
    if view.startswith((":material/add:", ":material/person_add:")):
        add_person_form("teacher" if view.startswith(":material/person_add:") else "student")
        return
    if view.startswith(":material/upload:"):
        with st.container(border=True, key="card_import"):
            import_form()
        return
    st.session_state.pop("import_report", None)  # holds passwords, so it goes when the page is left
    if view.startswith(":material/restart_alt:"):
        st.write("The weekly board restarts by itself every Monday. Use this to restart it now.")
        confirm("Reset weekly leaderboard", "weekly", reset_weekly)
        return
    teachers = view.startswith(":material/co_present:")
    a, b, c = st.columns(3)
    word = a.text_input("Search by name, Roll No or email").strip().lower()
    class_name = b.selectbox("Class", ["All"] + class_names(), key="class_filter")
    role = "teacher" if teachers else c.selectbox("Role", ["All", "student", "teacher", "admin"], key="role_filter")
    like = f"%{word}%"
    in_class = "%" + re.sub(r"([!%_])", r"!\1", CLASS_SEP + class_name + CLASS_SEP) + "%"
    found = rows("""SELECT u.*, (SELECT COUNT(*) FROM results r WHERE r.user_id=u.id) AS taken,
                    (SELECT AVG(r.score) FROM results r WHERE r.user_id=u.id) AS average,
                    (SELECT COUNT(*) FROM quizzes q WHERE q.created_by=u.id) AS papers FROM users u
                    WHERE (LOWER(u.name) LIKE ? OR u.email LIKE ? OR LOWER(u.roll_no) LIKE ?)
                    AND (?='All' OR ? || u.class_name || ? LIKE ? ESCAPE '!') AND (?='All' OR u.role=?)
                    ORDER BY u.class_name, u.roll_no, u.name LIMIT 300""", like, like, like, class_name, CLASS_SEP, CLASS_SEP, in_class, role, role)
    st.caption(f"{len(found)} user(s) shown" + (". Search to find others." if len(found) == 300 else ""))
    if not found:
        if teachers:
            st.html('<div class="q-empty">No teachers here yet. Press Add teacher to make an account.</div>')
        return
    st.dataframe(pd.DataFrame([{"Teacher ID" if teachers else "Roll No": u["roll_no"], "Name": u["name"], "Class": u["class_name"],
                                "Email": real_email(u), "Role": u["role"], "Status": "Blocked" if u["banned"] else "Active",
                                **({"Papers made": u["papers"]} if teachers else
                                   {"Attempts": u["taken"], "Average %": round(float(u["average"]), 1) if u["taken"] else None})}
                               for u in found]), hide_index=True)
    people = {u["id"]: u for u in found}
    picked = st.selectbox("Manage user", list(people), index=None, placeholder="Choose a user", key="manage",
                          format_func=lambda i: f"{people[i]['name']} - {login_name(people[i])}" if i in people else "?")
    if picked not in people:
        return
    u = people[picked]
    s = user_stats(picked)
    kpis([("Total XP", f"{s['xp']:,}"), ("Attempts", s["taken"]),
          ("Accuracy", f"{s['accuracy']}%")])
    history = rows("SELECT quiz_id, quiz_title, test_type, marks, total_marks, score, xp, submitted_at FROM results WHERE user_id=? "
                   "ORDER BY submitted_at DESC LIMIT 500", picked)
    if history:
        st.dataframe(pd.DataFrame([{"Paper": h["quiz_title"], "Marks": f"{num(h['marks'])} / {num(h['total_marks'])}",
                                    "Percent": h["score"], "Grade": grade(h["score"]), "XP": h["xp"],
                                    "Date": when(h["submitted_at"])} for h in history]), hide_index=True)
        st.download_button(":material/print: Progress report for parents", progress_report(u, history), file_name(u["name"]) + "_report.html",
                           "text/html")
    face = get_profiles([picked]).get(picked, {})
    if face.get("photo") or face.get("status"):
        with st.container(border=True, key="card_face"):
            st.html(f'<div class="q-head">{avatar(u["name"], face, "q-av q-av-pod")}<div><div class="q-name">Photo and status</div>'
                    f'{status_html(face)}</div></div>')
            with st.container(key="tabs_face"):
                a, b = st.columns(2)
                a.button(":material/hide_image: Remove photo", key="face_photo", width="stretch", disabled=not face.get("photo"),
                         on_click=clear_face, args=(picked, "photo"))
                b.button(":material/speaker_notes_off: Remove status", key="face_status", width="stretch",
                         disabled=not face.get("status"), on_click=clear_face, args=(picked, "status"))
    edit_user_form(u)
    if picked == user["id"]:
        st.info("This is your own account, so block, role and delete are off.")
        return
    roles = ["student", "teacher", "admin"]
    new_role = st.selectbox("Change role", roles, index=roles.index(u["role"]), key=f"role_{picked}")
    with st.container(key="tabs_user"):
        a, b, c = st.columns(3)
        a.button("Save role", disabled=new_role == u["role"], width="stretch", on_click=set_role, args=(picked, new_role))
        b.button(":material/check_circle: Unblock user" if u["banned"] else ":material/block: Block user", width="stretch", on_click=toggle_ban, key="block_user",
                 args=(picked, 0 if u["banned"] else 1))
        with c.popover(":material/delete: Delete user", width="stretch"):
            st.write("This also deletes all results of this user.")
            confirm("Delete user", f"user_{picked}", delete_user, picked, user["id"])


def backup_file():
    users = [{"Roll No": u["roll_no"], "Name": u["name"], "Class": u["class_name"], "Email": real_email(u), "Role": u["role"],
              "Joined": when(u["created_at"])} for u in rows("SELECT * FROM users ORDER BY role, class_name, roll_no, name")]
    papers = [{"Paper": q["title"], "Category": q["category"] or "", "Type": q["test_type"], "Difficulty": q["difficulty"], "Status": q["status"],
               "Minutes": q["minutes"], "Marks each": q["marks"], "Marks cut": q["minus"], "Questions": q["bank"], "Attempts": q["plays"]}
              for q in staff_quizzes({"role": "admin"})]
    questions = [{"paper": x["title"], **dict(zip(COLUMNS, [x["question"], *(json.loads(x["options"]) + [""] * 5)[:5],
                                                           LETTERS[x["correct"]], x["explanation"]]))}
                 for x in rows("SELECT q.title, x.question, x.options, x.correct, x.explanation FROM questions x "
                               "JOIN quizzes q ON q.id=x.quiz_id ORDER BY q.created_at, x.pos")]
    results = [{"Roll No": r["roll_no"], "Student": r["name"], "Class": r["class_name"], "Paper": r["quiz_title"], "Type": r["test_type"],
                "Marks": r["marks"], "Total": r["total_marks"], "Percent": r["score"], "XP": r["xp"], "Submitted": when(r["submitted_at"])}
               for r in rows("SELECT u.roll_no, u.name, u.class_name, r.quiz_title, r.test_type, r.marks, r.total_marks, r.score, r.xp, "
                             "r.submitted_at FROM results r JOIN users u ON u.id=r.user_id ORDER BY r.submitted_at")]
    bank = [{"Category": x["category"] or "", "Chapter": x["chapter"], "Difficulty": x["difficulty"], "Class": x["class_name"],
             **dict(zip(COLUMNS, [x["question"], *(json.loads(x["options"]) + [""] * 5)[:5], LETTERS[x["correct"]], x["explanation"]]))}
            for x in rows("SELECT b.*, c.title AS category FROM bank b LEFT JOIN categories c ON c.id=b.category_id ORDER BY c.title, b.chapter")]
    return xlsx_bytes({"Users": users, "Papers": papers, "Questions": questions, "Question bank": bank, "Results": results})


# ---- full backup
# Everything except logins of browsers, email codes and quizzes that are running at this moment.
BACKUP_TABLES = {"users": "Users", "categories": "Categories", "quizzes": "Papers", "questions": "Questions in papers", "bank": "Question bank",
                 "results": "Results", "notices": "Notices", "terms": "Terms", "remarks": "Teacher's remarks", "reports": "Reported questions",
                 "images": "Pictures", "profiles": "Profile photos", "settings": "Settings"}
BACKUP_LIMIT = 400_000_000  # bytes after unpacking


def table_columns(run, table):
    return [c[0] for c in run(f"SELECT * FROM {table} LIMIT 0").description]


def full_backup():
    """A zip file with one text file for each table, and a list that proves the file is complete."""
    out, about = io.BytesIO(), {"app": "qwizly", "made": now(), "tables": {}}
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as z, tx() as run:
        for table in BACKUP_TABLES:
            columns = table_columns(run, table)
            total, mark, last = 0, hashlib.sha256(), ""
            with z.open(f"{table}.jsonl", "w", force_zip64=True) as file:
                file.write(line := (json.dumps(columns) + "\n").encode())
                mark.update(line)
                while True:  # big tables are read in parts, so the server does not run out of memory
                    part = (run(f"SELECT * FROM {table} WHERE id>? ORDER BY id LIMIT 500", last) if "id" in columns else
                            run(f"SELECT * FROM {table}" + (" WHERE k<>'admin_secret'" if table == "settings" else ""))).fetchall()
                    for row in part:
                        file.write(line := (json.dumps(list(row)) + "\n").encode())
                        mark.update(line)
                    total += len(part)
                    if "id" not in columns or len(part) < 500:
                        break
                    last = part[-1][columns.index("id")]
            about["tables"][table] = {"rows": total, "sha256": mark.hexdigest()}
        z.writestr("about.json", json.dumps(about))
    return out.getvalue()


def read_backup(data):
    """Check a backup file. Returns ({made, tables: {name: (columns, rows)}}, error). Nothing is saved here."""
    try:
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            if sum(f.file_size for f in z.infolist()) > BACKUP_LIMIT:
                return None, "This file is too big."
            about = json.loads(z.read("about.json"))
            if about["app"] != "qwizly":
                raise ValueError("another app")
            tables = {}
            for table, info in about["tables"].items():
                if table not in BACKUP_TABLES:
                    return None, "This backup was made by a newer version of Qwizly. Update app.py first."
                raw = z.read(f"{table}.jsonl")
                columns, *lines = [json.loads(x) for x in raw.decode().split("\n") if x]
                if hashlib.sha256(raw).hexdigest() != info["sha256"] or len(lines) != info["rows"]:
                    return None, "This backup file is damaged. Please use another copy."
                tables[table] = (columns, lines)
            if not {"users", "quizzes", "questions", "results", "settings"} <= set(tables):
                raise ValueError("tables are missing")
            return {"made": int(about["made"]), "tables": tables}, None
    except Exception as error:
        print("Qwizly could not read a backup:", type(error).__name__, error)
        return None, "This is not a Qwizly backup file. Choose the .zip file that you downloaded with Prepare full backup."


def restore_backup(backup, admin_id):
    """Replace all data with the backup. It is one transaction: it works completely, or nothing changes.

    The admin who does it, and the admin of the secrets, keep their present password, so nobody is locked out.
    Returns (id of this admin after the restore, error)."""
    try:
        with tx() as run:
            keep = dicts(run("SELECT * FROM users WHERE id=? OR email=?", admin_id, str(secret("ADMIN_EMAIL")).strip().lower()))
            for table in ("attempts", "tokens"):
                run(f"DELETE FROM {table}")
            for table in BACKUP_TABLES:
                run(f"DELETE FROM {table}" + (" WHERE k<>'admin_secret'" if table == "settings" else ""))
                if table not in backup["tables"]:  # made before this table existed
                    continue
                columns, lines = backup["tables"][table]
                if not set(columns) <= set(table_columns(run, table)):
                    raise RuntimeError("This backup was made by a newer version of Qwizly. Update app.py first.")
                insert_many(run, table, columns, lines, 10 if table in ("images", "profiles") else 200)
            run("INSERT INTO settings(k, v) VALUES('seeded', '1') ON CONFLICT DO NOTHING")
            for u in keep:
                same = run("SELECT id FROM users WHERE id=? OR email=?", u["id"], u["email"]).fetchone()
                if same:
                    run("UPDATE users SET role='admin', pw=?, verified=?, banned=0, fails=0, locked_until=0 WHERE id=?", u["pw"], u["verified"], same[0])
                else:
                    if run("SELECT id FROM users WHERE roll_no<>'' AND LOWER(roll_no)=?", u["roll_no"].lower()).fetchone():
                        u["roll_no"] = ""
                    insert_many(run, "users", list(u), [list(u.values())])
                if u["id"] == admin_id:
                    admin_id = same[0] if same else u["id"]
            fill_roll_numbers(run)
    except Exception as error:
        print("Qwizly could not restore a backup:", type(error).__name__, error)
        return None, (str(error) if type(error) is RuntimeError else "The backup could not be restored.") + " Nothing was changed."
    school_info.clear()
    return admin_id, None


def backup_box(user):
    ss = st.session_state
    st.subheader("Full backup and restore")
    st.caption("One file with everything: accounts with their passwords, papers, questions, pictures, results, XP and settings. "
               "Make one every week and before each update.")
    st.warning("Keep this file private. It has the data of all students. The passwords in it are scrambled, but do not share it or put it in GitHub.")
    if st.button(":material/save: Prepare full backup", key="make_full"):
        with st.spinner("Preparing the backup..."):
            ss.full_backup = full_backup()
    if ss.get("full_backup"):
        st.download_button(":material/download: Download full backup", ss.full_backup,
                           f"Qwizly_backup_{datetime.now(TZ):%Y-%m-%d_%H-%M}.zip", "application/zip", key="get_full", type="primary")
    with st.expander(":material/settings_backup_restore: Restore from a backup"):
        ver = ss.get("restore_no", 0)
        upload = st.file_uploader("Backup file (.zip)", type=["zip"], key=f"restore_{ver}")
        if not upload:
            return
        mark = hashlib.sha256(upload.getvalue()).hexdigest()
        if ss.get("restore", {}).get("mark") != mark:
            ss.restore = {"mark": mark, "read": read_backup(upload.getvalue())}
        backup, error = ss.restore["read"]
        if error:
            st.error(error)
            return
        st.write(f"This backup was made on **{when(backup['made'])}**.")
        have = one("SELECT " + ", ".join(f"(SELECT COUNT(*) FROM {t}) AS {t}" for t in BACKUP_TABLES))
        st.dataframe(pd.DataFrame([{"Data": label, "In the backup": len(backup["tables"].get(t, ((), ()))[1]), "In the app now": have[t]}
                                   for t, label in BACKUP_TABLES.items() if t != "settings"]), hide_index=True)
        st.error("Restore replaces everything in the app. All changes made after the backup are deleted, and running quizzes stop. "
                 "First download a full backup of today, and do this when no student is taking a test.")
        sure = st.checkbox("Yes, replace all data with this backup", key=f"sure_restore_{ver}")
        if st.button("Restore this backup", key="do_restore", disabled=not sure):
            with st.spinner("Restoring. Please do not close this page..."):
                admin_id, error = restore_backup(backup, user["id"])
            if error:
                st.error(error)
                return
            for k in ("restore", "full_backup", "backup"):
                ss.pop(k, None)
            ss.uid, ss.restore_no = admin_id, ver + 1
            flash("Backup restored. Everybody else has to log in again.")
            st.rerun()


# ---- notices
def delete_notice(user, notice_id):
    if user["role"] == "admin":
        execute("DELETE FROM notices WHERE id=?", notice_id)
    else:
        execute("DELETE FROM notices WHERE id=? AND created_by=?", notice_id, user["id"])
    flash("Notice deleted.")


def notice_form(user, notice=None):
    """Write a new notice, or change a posted one."""
    ss = st.session_state
    n = notice or {"id": f"new{ss.get('notice_no', 0)}", "title": "", "body": "", "class_name": "", "expires": 0, "image": ""}
    key = n["id"]
    with st.form(f"notice_{key}"):
        title = st.text_input("Title", n["title"], max_chars=100, placeholder="For example: Weekly test on Friday", key=f"nt_{key}")
        body = st.text_area("Message (optional)", n["body"], max_chars=1000, key=f"nb_{key}")
        if n["image"]:
            st.html(picture_html(n["image"], n["title"]))
        upload = st.file_uploader("Change the photo" if n["image"] else "Photo (optional)", type=["png", "jpg", "jpeg", "webp"], key=f"ni_{key}")
        drop = st.checkbox("Remove the photo", key=f"nx_{key}") if n["image"] else False
        a, b = st.columns(2)
        options = ["All classes"] + class_names([n["class_name"]] if n["class_name"] else [])
        class_name = a.selectbox("For", options, index=options.index(n["class_name"] or "All classes"), key=f"nc_{key}")
        until = datetime.fromtimestamp(n["expires"] - 1, TZ).date() if n["expires"] else None
        last = b.date_input("Show until (optional)", until, min_value=min(today(), until or today()), key=f"nd_{key}")
        sent = st.form_submit_button("Save changes" if notice else ":material/campaign: Post notice", type="primary", width="stretch")
    if not sent:
        return
    image, error = question_picture(upload) if upload else ("" if drop else n["image"], None)
    if not title.strip():
        error = "Write a title."
    if error:
        st.error(error)
        return
    values = (title.strip(), body.strip(), "" if class_name == "All classes" else class_name,
              day_start(last + timedelta(days=1)) if last else 0, image)
    if notice:
        execute("UPDATE notices SET title=?, body=?, class_name=?, expires=?, image=? WHERE id=? AND (created_by=? OR ?='admin')",
                *values, notice["id"], user["id"], user["role"])
        ss.pop("edit_note", None)
    else:
        execute("INSERT INTO notices(title, body, class_name, expires, image, id, created_by, created_at) VALUES(?,?,?,?,?,?,?,?)",
                *values, new_id(), user["id"], now())
        ss.notice_no = ss.get("notice_no", 0) + 1
    flash("Notice saved." if notice else "Notice posted.")
    st.rerun()


def admin_notices(user):
    page_head("Notices", "Write a message for students. The newest 3 show on their home screen.", "طلباء کے لیے اعلانات")
    notice_form(user)
    found = rows("SELECT n.*, u.name AS writer FROM notices n LEFT JOIN users u ON u.id=n.created_by ORDER BY n.created_at DESC LIMIT 50")
    st.subheader(f"Posted notices ({len(found)})")
    if not found:
        st.html('<div class="q-empty">No notices yet.</div>')
    for n in found:
        with st.container(border=True, key=f"card_note_{n['id']}"):
            over = n["expires"] and n["expires"] <= now()
            info = [n["class_name"] or "All classes", n["writer"] or "Staff", when(n["created_at"])]
            info += ["Shown until " + when(n["expires"] - 1).split(",")[0]] if n["expires"] else []
            ended = '<span class="q-tag q-off">Ended</span>' if over else ""
            st.html(f'<div class="q-name">{esc(n["title"])}{ended}</div>{picture_html(n["image"], n["title"])}'
                    f'<div class="q-body">{esc(n["body"])}</div><div class="q-meta">{facts_html(info)}</div>')
            if user["role"] == "admin" or n["created_by"] == user["id"]:
                editing = st.session_state.get("edit_note") == n["id"]
                with st.container(key=f"tabs_note_{n['id']}"):
                    a, b = st.columns(2)
                    a.button("Close" if editing else ":material/edit: Edit", key=f"en_{n['id']}", width="stretch", on_click=to,
                             args=("notices",), kwargs={"edit_note": None if editing else n["id"]})
                    b.button(":material/delete: Delete", key=f"dn_{n['id']}", width="stretch", on_click=delete_notice, args=(user, n["id"]))
                if editing:
                    notice_form(user, n)


def admin_school(user):
    page_head("School", "Your school's name and logo appear on the login page, in the header and on result cards.")
    school = school_info(secret("DATABASE_URL"))
    with st.form("school"):
        name = st.text_input("School name", school.get("school_name", ""), max_chars=80, placeholder="For example: City Public School")
        line = st.text_input("Address or motto (optional)", school.get("school_line", ""), max_chars=120)
        if school.get("school_logo"):
            st.html(f'<img src="{esc(school["school_logo"])}" alt="Current logo" style="height:64px">')
        upload = st.file_uploader("School logo (PNG, JPG or WebP, under 200 KB)", type=["png", "jpg", "jpeg", "webp"])
        drop = st.checkbox("Remove the logo") if school.get("school_logo") else False
        signup = st.checkbox("Let new students sign up by themselves", switch("allow_signup"),
                             help="When this is off, only staff can add students.")
        edit = st.checkbox("Let students change their own name and class", switch("student_edit"),
                           help="Turn this off if you make papers for one class only.")
        faces = st.checkbox("Let students add a profile photo and status", switch("student_profiles"))
        reports = st.checkbox("Let students report mistakes in questions", switch("student_reports"))
        st.subheader("Login page photos")
        st.write("The login page shows drawings of professions. To use real photos, choose one wide group photo, or 2 to 6 "
                 "portraits together. A single photo is shown whole. Name each portrait by its "
                 "profession, like `Scientist.jpg`, and the name appears under the photo. Free photos: unsplash.com or pexels.com.")
        has_photos = (school.get("photos") or "[]") != "[]"
        if has_photos:
            st.html(people_html("q-people q-small"))
        uploads = st.file_uploader("Photos (these replace the ones shown now)", type=["png", "jpg", "jpeg", "webp"],
                                   accept_multiple_files=True)
        clear = st.checkbox("Remove the photos and show the drawings") if has_photos else False
        sent = st.form_submit_button("Save", type="primary", width="stretch")
    with st.container(border=True, key="card_restore"):
        backup_box(user)
    with st.container(border=True, key="card_backup"):
        st.subheader("Copy of your data in Excel")
        st.caption("All users, papers, questions and results, for your own records. It has no passwords and cannot be restored.")
        if st.button("Prepare Excel file", key="make_backup"):
            st.session_state.backup = backup_file()
        if st.session_state.get("backup"):
            st.download_button(":material/download: Download copy", st.session_state.backup, f"Qwizly_data_{today()}.xlsx", XLSX, key="get_backup")
    if not sent:
        return
    image, error = icon_data(upload) if upload else ("" if drop else school.get("school_logo", ""), None)
    if error:
        st.error(error.replace("Icon", "Logo"))
        return
    photos = school.get("photos") or "[]"
    if uploads:
        made = [photo_data(p, len(uploads) == 1) for p in uploads[:6]]
        if None in made:
            st.error("One of the photos could not be read. Please use PNG, JPG or WebP photos.")
            return
        photos = json.dumps(made)
    elif clear:
        photos = "[]"
    with tx() as run:
        for k, v in (("student_profiles", str(int(faces))), ("allow_signup", str(int(signup))), ("student_edit", str(int(edit))), ("student_reports", str(int(reports))),
                     ("photos", photos), ("school_name", " ".join(name.split())), ("school_line", line.strip()), ("school_logo", image)):
            run("INSERT INTO settings(k, v) VALUES(?,?) ON CONFLICT(k) DO UPDATE SET v=excluded.v", k, v)
    school_info.clear()
    flash("School details saved.")
    st.rerun()


def admin_panel(user):
    boss = user["role"] == "admin"
    pages = {"dash": (":material/dashboard: Dashboard", admin_dashboard), "create": (":material/add_circle: Create", admin_create),
             "papers": (":material/description: Papers", admin_papers), "questions": (":material/quiz: Questions", admin_questions),
             "results": (":material/bar_chart: Results", admin_results), "analytics": (":material/insights: Analytics", admin_analytics)}
    pages["notices"] = (":material/campaign: Notices", admin_notices)
    if boss:
        pages["cats"] = (":material/folder: Categories", admin_categories)
        pages["classes"] = (":material/school: Classes", admin_classes)
        pages["users"] = (":material/group: Users", admin_users)
        pages["school"] = (":material/settings: School", admin_school)
    page = st.session_state.get("apage", "dash")
    page = page if page in pages else "dash"
    if page != "users":
        st.session_state.pop("import_report", None)
    if page != "school":
        for k in ("backup", "full_backup", "restore"):  # big, and private
            st.session_state.pop(k, None)
    with st.container(key="row_head"):
        a, b = st.columns([5, 2])
        with a:
            brand_bar("Admin" if boss else "Teacher")
        with b.popover(f":material/account_circle: {md(user['name'].split()[0])}", width="stretch"):
            st.button(":material/smartphone: Student view", width="stretch",
                      on_click=lambda: st.session_state.update(student_view=True, page="home"))
            st.button(":material/logout: Log out", width="stretch", on_click=log_out)
    with st.container(key="nav_admin"):
        for col, (name, (label, _)) in zip(st.columns(len(pages)), pages.items()):
            col.button(label, key=f"anav_{name}", width="stretch", type="primary" if name == page else "tertiary",
                       on_click=to, args=(name,))
    if boss and page in ("dash", "users") and not secret("DATABASE_URL"):
        st.warning("Data is saved in a temporary file. On Streamlit Cloud it is lost when the app restarts. "
                   "Add DATABASE_URL in the app secrets before real students join.")
    finish_expired()
    pages[page][1](user)


# ------------------------------------------------------------------ start
def main():
    ss = st.session_state
    use_light_theme()
    try:
        init_db(secret("DATABASE_URL"), str(secret("ADMIN_EMAIL")), str(secret("ADMIN_PASSWORD")),
                sha(repr((SCHEMA, NEW_COLUMNS))))
        user = current_user()
    except Exception as error:
        print("Qwizly database error:", type(error).__name__, error)
        st.error("The database is not reachable. App owner: check DATABASE_URL in the secrets and the app logs.")
        st.stop()
    ss.setdefault("page", "home")
    staff = bool(user) and user["role"] in ("admin", "teacher") and not ss.get("student_view")
    width = 1100 if staff else 720 if user else 1060
    st.html(CSS.replace("__WIDTH__", str(width)))
    if not ss.get("splash_done"):
        ss.splash_done = True
        st.html(f'<div class="q-splash">{logo(120)}<b>Qwizly</b><span>Learn. Play. Win.</span>'
                f'<div class="q-load"><i></i></div>{people_html("q-parade")}</div>')
    if ss.get("cookie"):
        st.html(ss.pop("cookie"), unsafe_allow_javascript=True)
    if ss.get("flash"):
        st.toast(ss.pop("flash"))

    if not user:
        auth_page()
    elif staff:
        admin_panel(user)
    else:
        screens = {"home": home_page, "quizzes": quizzes_page, "play": play_page, "result": result_page,
                   "review": review_page, "practice": practice_page, "board": leaderboard_page, "profile": profile_page}
        screens.get(ss.page, home_page)(user)
        if ss.page != "play":
            bottom_nav()


main()
