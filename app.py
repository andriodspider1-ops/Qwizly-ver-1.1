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
from contextlib import contextmanager
from datetime import datetime, timedelta
from email.message import EmailMessage
from pathlib import Path
from urllib.parse import quote
from zoneinfo import ZoneInfo

import pandas as pd
import streamlit as st

# ------------------------------------------------------------------ settings
TZ = ZoneInfo("Asia/Karachi")
XP_CORRECT, XP_PERFECT, XP_STREAK = 10, 50, 20
BADGE_ABOVE = 85          # "Top Performer" when score is above this
RETAKE_EARNS_XP = False   # True lets students earn quiz XP again on every retake
NEGATIVE_MARK = 0.25      # marks cut per wrong answer when a quiz has negative marking on
REMEMBER_DAYS = 30
QUIZ_SIZES = [10, 20, 50]
LEVELS = ["Easy", "Medium", "Hard"]
CLASSES = [f"Class {n}" for n in range(6, 13)] + ["Entry Test", "CSS", "Job Test Preparation"]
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
    "CREATE INDEX IF NOT EXISTS ix_questions_quiz ON questions(quiz_id)",
    "CREATE INDEX IF NOT EXISTS ix_results_user ON results(user_id)",
    "CREATE INDEX IF NOT EXISTS ix_results_time ON results(submitted_at)",
]


class PgPool:
    """Small PostgreSQL pool that replaces connections the server has closed."""

    def __init__(self, url, size=8):
        import psycopg2
        self.connect = lambda: psycopg2.connect(url, connect_timeout=10)
        self.free, self.slots = queue.LifoQueue(), threading.BoundedSemaphore(size)

    @contextmanager
    def use(self):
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
                yield conn
                conn.commit()
            except BaseException:
                try:
                    conn.rollback()
                except Exception:
                    conn.close()
                raise
            finally:
                if not conn.closed:
                    self.free.put((conn, time.time()))


@st.cache_resource(show_spinner=False)
def pg_pool(url):
    return PgPool(url)


@contextmanager
def tx():
    """One transaction. Gives run(sql, *args) -> cursor. SQL uses ? on both databases."""
    url = secret("DATABASE_URL")
    if url:
        with pg_pool(url).use() as conn:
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
    with tx() as run:
        return dicts(run(sql, *args))


def one(sql, *args):
    found = rows(sql, *args)
    return found[0] if found else None


def execute(sql, *args):
    with tx() as run:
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
def init_db(url, admin_email, admin_password):
    """Create tables, starter quizzes (once) and the admin from secrets."""
    with tx() as run:
        if not url:
            run("PRAGMA journal_mode=WAL")
        for statement in SCHEMA:
            run(statement)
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
            if not found:
                run("INSERT INTO users(id, name, email, role, pw, verified, created_at) VALUES(?,?,?,?,?,1,?)",
                    new_id(), "Admin", email, "admin", hash_pw(admin_password), now())
            elif found[0]["role"] != "admin":
                run("UPDATE users SET role='admin', pw=?, verified=1, banned=0 WHERE id=?",
                    hash_pw(admin_password), found[0]["id"])
                run("DELETE FROM tokens WHERE user_id=?", found[0]["id"])
    return True


# ------------------------------------------------------------------ accounts
def valid_email(email):
    return bool(re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email)) and len(email) <= 200


def sign_up(name, email, password, class_name):
    """Returns (user_id, error)."""
    name, email = " ".join(name.split()), email.strip().lower()
    if not 2 <= len(name) <= 60:
        return None, "Enter your name (2 to 60 letters)."
    if not valid_email(email):
        return None, "Enter a valid email address."
    if len(password) < 8:
        return None, "Password must be at least 8 characters."
    if email == str(secret("ADMIN_EMAIL")).strip().lower():
        return None, "This email already has an account. Please log in."
    uid = new_id()
    made = execute("INSERT INTO users(id, name, email, class_name, pw, created_at) VALUES(?,?,?,?,?,?) "
                   "ON CONFLICT DO NOTHING", uid, name, email, class_name, hash_pw(password), now())
    return (uid, None) if made else (None, "This email already has an account. Please log in.")


def log_in(email, password):
    """Returns (user_id, error). Locks for 10 minutes after 8 wrong passwords."""
    user = one("SELECT * FROM users WHERE email=?", email.strip().lower())
    if user and user["locked_until"] > now():
        return None, "Too many wrong tries. Please wait 10 minutes and try again."
    good = check_pw(password, user["pw"] if user else "")
    if not good:
        if user:
            fails = user["fails"] + 1
            execute("UPDATE users SET fails=?, locked_until=? WHERE id=?",
                    0 if fails >= 8 else fails, now() + 600 if fails >= 8 else 0, user["id"])
        return None, "Email or password is wrong."
    if user["banned"]:
        return None, "This account is banned. Please contact your admin."
    execute("UPDATE users SET fails=0, locked_until=0 WHERE id=?", user["id"])
    return user["id"], None


def google_user(email, name):
    """Find or create the account for a verified Google email."""
    email = email.strip().lower()
    user = one("SELECT * FROM users WHERE email=?", email)
    if not user:
        execute("INSERT INTO users(id, name, email, class_name, verified, created_at) VALUES(?,?,?,?,1,?) "
                "ON CONFLICT DO NOTHING", new_id(), (name or email.split("@")[0])[:60], email, "", now())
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
    if len(password) < 8:
        return "Password must be at least 8 characters."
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


def begin_session(uid, remember=False):
    st.session_state.uid = uid
    st.session_state.page = "home"
    if remember:
        token = pysecrets.token_urlsafe(32)
        execute("INSERT INTO tokens(hash, user_id, expires) VALUES(?,?,?)", sha(token), uid,
                now() + REMEMBER_DAYS * 86400)
        st.session_state.token = token
        cookie_js(token, REMEMBER_DAYS * 86400)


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
        row = one("SELECT user_id FROM tokens WHERE hash=? AND expires>?", sha(token), now()) if token else None
        if row:
            begin_session(row["user_id"])
    if "uid" not in ss and google_email():
        begin_session(google_user(google_email(), st.user.get("name"))["id"])
    if "uid" not in ss:
        return None
    user = one("SELECT * FROM users WHERE id=?", ss.uid)
    if not user or user["banned"]:
        del ss["uid"]
        ss.signed_out = True
        ss.auth_error = "This account is banned or was removed. Please contact your admin."
        return None
    if now() - user["last_seen"] > 600:
        execute("UPDATE users SET last_seen=? WHERE id=?", now(), user["id"])
    return user


# ------------------------------------------------------------------ quiz engine
def open_attempt(uid):
    a = one("SELECT * FROM attempts WHERE user_id=?", uid)
    if a:
        a["questions"], a["answers"] = json.loads(a["questions"]), json.loads(a["answers"])
    return a


def start_attempt(uid, quiz_id):
    """Start a quiz. If another one is already running, that one is returned."""
    quiz = one("SELECT q.* FROM quizzes q JOIN categories c ON c.id=q.category_id "
               "WHERE q.id=? AND q.status='published' AND c.active=1", quiz_id)
    if quiz:
        bank = rows("SELECT id, question, options, correct, explanation FROM questions WHERE quiz_id=? "
                    "ORDER BY pos, id", quiz_id)
        if quiz["randomize"]:
            random.shuffle(bank)
        chosen = [{"q": b["question"], "o": json.loads(b["options"]), "c": b["correct"], "e": b["explanation"]}
                  for b in bank[:quiz["question_count"]]]
        if chosen:
            t = now()
            execute("""INSERT INTO attempts(id, user_id, quiz_id, quiz_title, category_id, questions, answers, negative,
                       started_at, deadline) VALUES(?,?,?,?,?,?,?,?,?,?) ON CONFLICT DO NOTHING""",
                    new_id(), uid, quiz_id, quiz["title"], quiz["category_id"], json.dumps(chosen),
                    json.dumps([None] * len(chosen)), quiz["negative"], t, t + quiz["minutes"] * 60)
    return open_attempt(uid)


def save_answer(uid, attempt_id, index, choice):
    a = open_attempt(uid)
    if a and a["id"] == attempt_id and now() < a["deadline"]:
        a["answers"][index] = choice
        execute("UPDATE attempts SET answers=? WHERE id=?", json.dumps(a["answers"]), attempt_id)


def finish_attempt(uid):
    """Grade on the server and save the result once. Returns the result id."""
    a = open_attempt(uid)
    if not a:
        return None
    total = len(a["questions"])
    correct = sum(ans == q["c"] for q, ans in zip(a["questions"], a["answers"]))
    skipped = sum(ans is None for ans in a["answers"])
    wrong = total - correct - skipped
    marks = correct - (NEGATIVE_MARK * wrong if a["negative"] else 0)
    score = round(max(0, marks) / total * 100, 1)
    seconds = min(now(), a["deadline"]) - a["started_at"]
    with tx() as run:
        # deleting the attempt is the guard: a double click finds nothing left to grade
        if run("DELETE FROM attempts WHERE id=?", a["id"]).rowcount != 1:
            return a["id"]
        user = dicts(run("SELECT streak, last_day FROM users WHERE id=?", uid))[0]
        first = not run("SELECT id FROM results WHERE user_id=? AND quiz_id=? LIMIT 1", uid, a["quiz_id"]).fetchone()
        xp, notes = 0, []
        if first or RETAKE_EARNS_XP:
            xp = correct * XP_CORRECT
            notes.append(f"{correct} correct +{xp}")
            if correct == total:
                xp += XP_PERFECT
                notes.append(f"Perfect score +{XP_PERFECT}")
        else:
            notes.append("Retake: quiz XP counts on the first try only")
        d = today()
        if correct and user["last_day"] != str(d):
            going = user["last_day"] == str(d - timedelta(days=1))
            streak = user["streak"] + 1 if going else 1
            if going:
                xp += XP_STREAK
                notes.append(f"{streak} day streak +{XP_STREAK}")
            run("UPDATE users SET streak=?, last_day=? WHERE id=?", streak, str(d), uid)
        detail = [{**q, "a": ans} for q, ans in zip(a["questions"], a["answers"])]
        run("INSERT INTO results(id, user_id, quiz_id, quiz_title, category_id, score, correct, wrong, skipped, seconds,"
            " xp, xp_note, detail, submitted_at) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?)", a["id"], uid, a["quiz_id"],
            a["quiz_title"], a["category_id"], score, correct, wrong, skipped, seconds, xp, "  •  ".join(notes),
            json.dumps(detail), now())
    return a["id"]


def user_stats(uid):
    r = one("SELECT COUNT(*) AS taken, COALESCE(SUM(xp),0) AS xp, COALESCE(SUM(correct),0) AS good, "
            "COALESCE(SUM(correct+wrong+skipped),0) AS total FROM results WHERE user_id=?", uid)
    return {"xp": int(r["xp"]), "taken": r["taken"],
            "accuracy": round(100 * int(r["good"]) / int(r["total"])) if r["total"] else 0}


def live_streak(user):
    d = today()
    return user["streak"] if user["last_day"] in (str(d), str(d - timedelta(days=1))) else 0


def period_start(period):
    d = today()
    if period == "Weekly":
        monday = day_start(d - timedelta(days=d.weekday()))
        reset = one("SELECT v FROM settings WHERE k='weekly_reset'")
        return max(monday, int(reset["v"]) if reset else 0)
    return day_start(d.replace(day=1)) if period == "Monthly" else 0


def leaderboard(period):
    board = rows("""SELECT u.id, u.name, u.class_name, SUM(r.xp) AS xp, AVG(r.score) AS score
                    FROM results r JOIN users u ON u.id=r.user_id
                    WHERE r.submitted_at>=? AND u.role='student' AND u.banned=0
                    GROUP BY u.id, u.name, u.class_name HAVING SUM(r.xp)>0
                    ORDER BY SUM(r.xp) DESC, AVG(r.score) DESC, u.name""", period_start(period))
    for n, row in enumerate(board, 1):
        row.update(rank=n, xp=int(row["xp"]), score=round(float(row["score"])))
    return board


# ------------------------------------------------------------------ staff rules
def can_edit(user, quiz):
    return bool(quiz) and (user["role"] == "admin" or (user["role"] == "teacher" and quiz["created_by"] == user["id"]))


def staff_quizzes(user):
    sql = """SELECT q.*, c.title AS category, (SELECT COUNT(*) FROM questions x WHERE x.quiz_id=q.id) AS bank
             FROM quizzes q LEFT JOIN categories c ON c.id=q.category_id"""
    if user["role"] == "admin":
        return rows(sql + " ORDER BY q.created_at DESC")
    return rows(sql + " WHERE q.created_by=? ORDER BY q.created_at DESC", user["id"])


def bank_size(quiz_id):
    return one("SELECT COUNT(*) AS n FROM questions WHERE quiz_id=?", quiz_id)["n"]


def unpublish_if_short(quiz_id):
    """A live quiz must keep enough questions. Returns True when it was moved to draft."""
    quiz = one("SELECT * FROM quizzes WHERE id=?", quiz_id)
    if quiz and quiz["status"] == "published" and bank_size(quiz_id) < quiz["question_count"]:
        execute("UPDATE quizzes SET status='draft' WHERE id=?", quiz_id)
        return True
    return False


def clean_question(text, options, answer, explanation):
    """Returns (question tuple, error)."""
    text, options = str(text).strip(), [str(o).strip() for o in options]
    if not text:
        return None, "question is empty"
    if any(not o for o in options):
        return None, "all 4 options are needed"
    if len({o for o in options}) < 4:
        return None, "two options are the same"
    letter = str(answer).strip().upper()
    if letter not in ("A", "B", "C", "D"):
        return None, "correct must be A, B, C or D"
    return (text, options, "ABCD".index(letter), str(explanation).strip()), None


def add_questions(quiz_id, items):
    base = time.time_ns() // 1000
    with tx() as run:
        for i, (text, options, correct, why) in enumerate(items):
            run("INSERT INTO questions(id, quiz_id, question, options, correct, explanation, pos) VALUES(?,?,?,?,?,?,?)",
                new_id(), quiz_id, text, json.dumps(options), correct, why, base + i)


COLUMNS = ["question", "option_a", "option_b", "option_c", "option_d", "correct", "explanation"]


def read_bulk(name, data):
    """Read a CSV or Excel file. Returns (good questions, list of problems)."""
    try:
        if name.lower().endswith(".xlsx"):
            df = pd.read_excel(io.BytesIO(data), dtype=str, keep_default_na=False)
        else:
            try:
                text = data.decode("utf-8-sig")
            except UnicodeDecodeError:
                text = data.decode("cp1252")
            df = pd.read_csv(io.StringIO(text), dtype=str, keep_default_na=False)
    except Exception:
        return [], ["The file could not be read. Please use the template."]
    df.columns = [str(c).strip().lower().replace(" ", "_") for c in df.columns]
    missing = [c for c in COLUMNS[:6] if c not in df.columns]
    if missing:
        return [], ["Missing columns: " + ", ".join(missing)]
    if "explanation" not in df.columns:
        df["explanation"] = ""
    good, problems = [], []
    for n, row in enumerate(df[COLUMNS].fillna("").astype(str).itertuples(index=False), 2):
        if not any(v.strip() for v in row):
            continue
        item, error = clean_question(row[0], row[1:5], row[5], row[6])
        good.append(item) if item else problems.append(f"Row {n}: {error}")
    return good, problems


def csv_bytes(df):
    """CSV for Excel. Text that looks like a formula is made harmless."""
    safe = df.map(lambda v: "'" + v if isinstance(v, str) and v[:1] in "=+-@" and v else v)
    return safe.to_csv(index=False).encode("utf-8-sig")


# ------------------------------------------------------------------ look and feel
LOGO = """<svg viewBox="0 0 100 100" width="{s}" height="{s}" role="img" aria-label="Qwizly logo">
<defs><linearGradient id="g{s}" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#4F46E5"/>
<stop offset="1" stop-color="#7C3AED"/></linearGradient></defs>
<rect width="100" height="100" rx="24" fill="url(#g{s})" stroke="#ffffff" stroke-opacity=".35" stroke-width="1.5"/>
<circle cx="46" cy="45" r="25" fill="none" stroke="#fff" stroke-width="10"/>
<path d="M64 63 L80 79" stroke="#fff" stroke-width="12" stroke-linecap="round"/>
<path d="M35 45 L44 54 L59 36" fill="none" stroke="#FF8A00" stroke-width="8" stroke-linecap="round" stroke-linejoin="round"/>
</svg>"""


def logo(size):
    return LOGO.format(s=size)


CSS = """<style>
@import url('https://fonts.googleapis.com/css2?family=Poppins:wght@400;500;600;700;800&display=swap');
:root{color-scheme:light}
.stApp{background:#F8F9FF;color:#1E1B4B}
.stApp,.stApp p,.stApp label,.stApp button,.stApp input,.stApp textarea,.stApp h1,.stApp h2,.stApp h3,.stApp h4
 {font-family:'Poppins','Nunito',sans-serif}
.stApp p,.stApp label,.stApp h1,.stApp h2,.stApp h3,.stApp h4{color:#1E1B4B}
header[data-testid="stHeader"]{background:transparent}
[data-testid="stMainBlockContainer"]{max-width:__WIDTH__px;padding:2.6rem 1rem 8rem;margin:0 auto}
.stApp button[kind="primary"],.stApp button[kind="primaryFormSubmit"]{background:#4F46E5;border-color:#4F46E5}
.stApp button[kind="primary"] p,.stApp button[kind="primaryFormSubmit"] p{color:#fff}
.stApp button[kind="secondary"],.stApp button[kind="secondaryFormSubmit"]{background:#fff;border-color:#D9D8F3}
.stApp button{border-radius:14px;min-height:46px;font-weight:600}
.stApp button:focus-visible{outline:3px solid #A5B4FC;outline-offset:2px}
.stApp button:disabled{opacity:.45}
[class*="st-key-cta_"] button{background:#F97316!important;border-color:#F97316!important}
[class*="st-key-cta_"] button p{color:#1E1B4B!important;font-weight:700}
[class*="st-key-opt_"] button{justify-content:flex-start;text-align:left;padding:12px 16px}
[class*="st-key-opt_"] button p{text-align:left;font-size:1rem}
[class*="st-key-card_"]{background:#fff;border-radius:18px}
[class*="st-key-row_"] [data-testid="stHorizontalBlock"]{flex-wrap:nowrap;gap:.6rem}
[class*="st-key-row_"] [data-testid="stColumn"]{min-width:0;flex:1 1 0;width:auto}
.st-key-row_nav{position:fixed;left:0;right:0;bottom:0;z-index:99;background:#fff;border-top:1px solid #E4E3F8;
 padding:8px max(10px,calc(50vw - 340px)) 10px;width:100%}
.st-key-row_nav button{padding:4px 2px;border-color:transparent}
.st-key-row_nav button p{font-size:.78rem}
@media(max-width:640px){.st-key-row_nav{padding-bottom:44px}.st-key-row_nav button p{font-size:.66rem}[data-testid="stMainBlockContainer"]{padding-bottom:10rem}}
.q-hero{background:linear-gradient(135deg,#4F46E5,#7C3AED);color:#fff;border-radius:22px;padding:20px 22px}
.q-hero b{font-size:1.4rem;display:block}
.q-top{display:flex;align-items:center;gap:12px;font-size:1.3rem;font-weight:800;color:#4F46E5}
.q-stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(72px,1fr));gap:10px}
.q-stat{background:#fff;border:1px solid #E4E3F8;border-radius:16px;padding:12px 8px;text-align:center}
.q-stat b{display:block;font-size:1.3rem;color:#4F46E5;overflow-wrap:anywhere}.q-stat span{font-size:.78rem;color:#55527A}
.q-tile{text-align:center;font-size:1.9rem;line-height:1.4}.q-tile img{width:44px;height:44px;object-fit:contain}
.q-name{font-weight:700;font-size:1.05rem;overflow-wrap:anywhere}.q-meta{color:#55527A;font-size:.86rem}
.q-tag{display:inline-block;border-radius:99px;padding:2px 10px;font-size:.74rem;font-weight:600;margin-left:6px}
.q-Easy{background:#DCFCE7;color:#166534}.q-Medium{background:#FFEDD5;color:#9A3412}.q-Hard{background:#FEE2E2;color:#991B1B}
.q-bar{height:10px;background:#E4E3F8;border-radius:99px;overflow:hidden}
.q-bar i{display:block;height:100%;background:linear-gradient(90deg,#4F46E5,#7C3AED)}
.q-line{display:flex;justify-content:space-between;align-items:center;font-weight:600}
.q-time{font-size:1.35rem;font-weight:800;color:#4F46E5;font-variant-numeric:tabular-nums}.q-low{color:#B91C1C}
.q-ask{background:#fff;border:1px solid #E4E3F8;border-radius:20px;padding:22px;font-size:1.15rem;font-weight:600;
 white-space:pre-wrap;overflow-wrap:anywhere}
.q-ring{width:150px;height:150px;border-radius:50%;margin:10px auto;display:grid;place-items:center}
.q-ring div{width:118px;height:118px;border-radius:50%;background:#F8F9FF;display:grid;place-items:center;
 font-size:1.9rem;font-weight:800;color:#4F46E5}
.q-mid{text-align:center}.q-big{font-size:1.7rem;font-weight:800}
.q-badge{display:inline-block;background:#FFEDD5;color:#9A3412;border-radius:99px;padding:6px 16px;font-weight:700}
.q-rev{background:#fff;border:1px solid #E4E3F8;border-radius:16px;padding:16px;margin-bottom:10px;overflow-wrap:anywhere}
.q-opt{border-radius:10px;padding:7px 12px;margin-top:6px;border:1px solid #E9E8FA}
.q-good{background:#DCFCE7;border-color:#22C55E;color:#14532D}.q-bad{background:#FEE2E2;border-color:#EF4444;color:#7F1D1D}
.q-pod{display:flex;align-items:flex-end;gap:10px;justify-content:center}
.q-pod>div{flex:1;max-width:180px;text-align:center;font-weight:600;font-size:.9rem;overflow-wrap:anywhere}
.q-step{border-radius:16px 16px 0 0;color:#fff;display:grid;place-items:center;font-size:1.5rem;font-weight:800;margin-top:8px}
.q-av{width:42px;height:42px;border-radius:50%;background:#E0E7FF;color:#3730A3;display:inline-grid;place-items:center;
 font-weight:700;flex:none}
.q-row{display:flex;align-items:center;gap:12px;background:#fff;border:1px solid #E4E3F8;border-radius:14px;
 padding:9px 14px;margin-bottom:8px}
.q-row>div:nth-child(3){flex:1;min-width:0;overflow-wrap:anywhere}
.q-me{background:#4F46E5;border-color:#4F46E5;color:#fff}.q-me .q-meta{color:#E0E7FF}
.q-splash{position:fixed;inset:0;z-index:999999;background:linear-gradient(145deg,#4F46E5,#7C3AED);color:#fff;
 display:flex;flex-direction:column;align-items:center;justify-content:center;gap:14px;pointer-events:none;
 animation:qout .4s ease 2.2s forwards}
.q-splash b{font-size:2.6rem;font-weight:800}
.q-load{width:180px;height:8px;border-radius:99px;background:#ffffff40;overflow:hidden}
.q-load i{display:block;height:100%;background:#FF8A00;animation:qload 2.1s ease forwards}
@keyframes qload{from{width:0}to{width:100%}}@keyframes qout{to{opacity:0;visibility:hidden}}
</style>"""


def use_light_theme():
    """Brand colours for Streamlit's own widgets, also for people on dark mode."""
    try:
        from streamlit import config
        if config.get_option("theme.primaryColor") != "#4F46E5":
            for key, value in {"base": "light", "primaryColor": "#4F46E5", "backgroundColor": "#F8F9FF",
                               "secondaryBackgroundColor": "#FFFFFF", "textColor": "#1E1B4B"}.items():
                config.set_option("theme." + key, value)
    except Exception:
        pass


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


# ------------------------------------------------------------------ login screens
def auth_page():
    ss = st.session_state
    mode = ss.setdefault("auth", "login")
    titles = {"login": ("Welcome Back!", "Login to continue your learning journey"),
              "signup": ("Create your account", "Join Qwizly and start earning XP"),
              "forgot": ("Reset password", "We will email you a 6 digit code")}
    st.html(f'<div class="q-mid">{logo(84)}<div class="q-big">{titles[mode][0]}</div>'
            f'<div class="q-meta">{titles[mode][1]}</div></div>')
    if ss.get("auth_error"):
        st.error(ss.pop("auth_error"))

    if mode == "login":
        with st.form("login"):
            email = st.text_input("Email", max_chars=200)
            password = st.text_input("Password", type="password", max_chars=200)
            remember = st.checkbox("Remember me")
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
        st.button("Don't have an account? **Sign Up**", type="tertiary", on_click=lambda: ss.update(auth="signup"))
        if not (secret("ADMIN_EMAIL") and secret("ADMIN_PASSWORD")):
            st.info("App owner: add ADMIN_EMAIL and ADMIN_PASSWORD in the app secrets to open the admin panel.")

    elif mode == "signup":
        with st.form("signup"):
            name = st.text_input("Name", max_chars=60)
            email = st.text_input("Email", max_chars=200)
            password = st.text_input("Password (8 or more characters)", type="password", max_chars=200)
            class_name = st.selectbox("Class", CLASSES, index=3)
            sent = st.form_submit_button("Sign Up", type="primary", width="stretch")
        if sent:
            uid, error = sign_up(name, email, password, class_name)
            if error:
                st.error(error)
            else:
                begin_session(uid)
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
                password = st.text_input("New password (8 or more characters)", type="password", max_chars=200)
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
    st.html('<div class="q-mid" style="font-size:2.4rem" aria-hidden="true">📚✏️</div>')


# ------------------------------------------------------------------ student screens
def live_quizzes():
    return rows("""SELECT q.*, c.title AS category, c.icon,
                   (SELECT COUNT(*) FROM results r WHERE r.quiz_id=q.id) AS plays
                   FROM quizzes q JOIN categories c ON c.id=q.category_id
                   WHERE q.status='published' AND c.active=1 ORDER BY plays DESC, q.created_at DESC""")


def play(uid, quiz_id):
    a = start_attempt(uid, quiz_id)
    if not a:
        flash("This quiz is not available right now.")
    else:
        if a["quiz_id"] != quiz_id:
            flash("Please finish this quiz first.")
        first_open = a["answers"].index(None) if None in a["answers"] else 0
        go("play", q_index=first_open)


def quiz_cards(user, quizzes, where):
    if not quizzes:
        st.info("No quizzes found.")
    for q in quizzes:
        with st.container(border=True, key=f"card_{where}_{q['id']}"):
            minus = " • Negative marking" if q["negative"] else ""
            st.html(f'<div class="q-name">{esc(q["icon"])} {esc(q["title"])}'
                    f'<span class="q-tag q-{q["difficulty"]}">{q["difficulty"]}</span></div>'
                    f'<div class="q-meta">{esc(q["category"])} • {q["question_count"]} questions • '
                    f'{q["minutes"]} min{minus}</div>')
            st.button("▶ Play", key=f"cta_{where}_{q['id']}", type="primary", width="stretch",
                      on_click=play, args=(user["id"], q["id"]))


def home_page(user):
    st.html(f'<div class="q-top">{logo(40)} Qwizly</div>')
    streak = live_streak(user)
    fire = f"<div>🔥 {streak} day streak</div>" if streak else ""
    st.html(f'<div class="q-hero"><b>Hello, {esc(user["name"].split()[0])}! 👋</b>'
            f'Ready to test your knowledge today?{fire}</div>')
    a = open_attempt(user["id"])
    if a:
        st.warning(f"Your quiz **{md(a['quiz_title'])}** is still running.")
        st.button("Resume quiz", key="cta_resume", type="primary", width="stretch", on_click=play,
                  args=(user["id"], a["quiz_id"]))
    find = st.text_input("Search quizzes", placeholder="Search quizzes...", label_visibility="collapsed", key="find")
    quizzes = live_quizzes()
    if find.strip():
        word = find.strip().lower()
        quiz_cards(user, [q for q in quizzes if word in (q["title"] + " " + q["category"]).lower()], "find")
        return
    s = user_stats(user["id"])
    stats_row([("Total XP", f"{s['xp']:,}"), ("Quizzes Taken", s["taken"]), ("Accuracy", f"{s['accuracy']}%")])
    st.subheader("Categories")
    cats = rows("SELECT * FROM categories WHERE active=1 ORDER BY sort_order, title")
    for i in range(0, len(cats), 3):
        with st.container(key=f"row_cats{i}"):
            for col, c in zip(st.columns(3), cats[i:i + 3]):
                with col:
                    icon = f'<img src="{esc(c["image"])}" alt="">' if c["image"] else esc(c["icon"])
                    st.html(f'<div class="q-tile">{icon}</div>')
                    st.button(md(c["title"]), key=f"cat_{c['id']}", width="stretch", on_click=go, args=("quizzes",),
                              kwargs={"cat_filter": c["title"]})
    st.subheader("Featured Quizzes")
    quiz_cards(user, quizzes[:4], "home")


def quizzes_page(user):
    st.header("Quizzes")
    quizzes = live_quizzes()
    names = ["All"] + sorted({q["category"] for q in quizzes})
    wanted = st.session_state.get("cat_filter", "All")
    if wanted not in names:
        names.append(wanted)
    category = st.selectbox("Category", names, key="cat_filter")
    level = st.radio("Difficulty", ["All"] + LEVELS, horizontal=True)
    quiz_cards(user, [q for q in quizzes if category in ("All", q["category"]) and level in ("All", q["difficulty"])],
               "list")


@st.fragment(run_every=1)
def timer(deadline):
    left = deadline - now()
    if left <= 0:
        st.rerun()  # the full run sees that time is over and submits
    st.html(f'<div class="q-line"><span>Time left</span>'
            f'<span class="q-time {"q-low" if left < 60 else ""}">⏱ {clock(left)}</span></div>')


def submit_quiz(uid):
    result_id = finish_attempt(uid)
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
    st.html(f'<div class="q-ask">{esc(q["q"])}</div>')
    for n, option in enumerate(q["o"]):
        chosen = a["answers"][i] == n
        st.button(f"{'✓' if chosen else 'ABCD'[n]}   {md(option)}", key=f"opt_{i}_{n}", width="stretch",
                  type="primary" if chosen else "secondary", on_click=save_answer, args=(user["id"], a["id"], i, n))
    left = sum(x is None for x in a["answers"])
    with st.container(key="row_move"):
        back, ahead = st.columns(2)
        back.button("← Previous", width="stretch", disabled=i == 0, on_click=move, args=(-1,))
        if i < total - 1:
            ahead.button("Next →", key="cta_next", type="primary", width="stretch", on_click=move, args=(1,))
        else:
            ahead.button("Submit quiz", key="cta_submit", type="primary", width="stretch", on_click=submit_quiz,
                         args=(user["id"],))
    if left and i == total - 1:
        st.warning(f"{left} question(s) are not answered yet.")
    if i < total - 1:
        with st.expander("Finish early"):
            st.write(f"{left} question(s) are not answered. You cannot come back after submitting.")
            st.button("Submit now", on_click=submit_quiz, args=(user["id"],))


def result_page(user):
    r = one("SELECT * FROM results WHERE id=? AND user_id=?", st.session_state.get("result_id", ""), user["id"])
    if not r:
        go("home")
        st.rerun()
    score = r["score"]
    shown = f"{score:g}%"
    title = ("Excellent!" if score > BADGE_ABOVE else "Well done!" if score >= 60 else
             "Good try!" if score >= 40 else "Keep practising!")
    if st.session_state.pop("party", False) and score >= 60:
        st.balloons()
    st.html(f'<div class="q-mid"><div style="font-size:3.2rem">{"🏆" if score >= 60 else "📚"}</div>'
            f'<div class="q-big">{title}</div><div class="q-meta">{esc(r["quiz_title"])}</div>'
            f'<div class="q-ring" style="background:conic-gradient(#22C55E {score}%,#E4E3F8 0)"><div>{shown}</div></div>'
            + ('<span class="q-badge">🏅 Top Performer!</span>' if score > BADGE_ABOVE else "") + "</div>")
    items = [("Correct", r["correct"]), ("Wrong", r["wrong"]), ("Time", clock(r["seconds"])), ("XP", f"+{r['xp']}")]
    if r["skipped"]:
        items.insert(2, ("Skipped", r["skipped"]))
    stats_row(items)
    st.caption(md(r["xp_note"]))
    text = f"I scored {shown} in \"{r['quiz_title']}\" on Qwizly and earned {r['xp']} XP! Learn. Play. Win."
    st.link_button("📤 Share Score on WhatsApp", "https://wa.me/?text=" + quote(text), width="stretch")
    st.button("Review Answers", type="primary", width="stretch", on_click=go, args=("review",))
    st.button("Retake Quiz", width="stretch", on_click=play, args=(user["id"], r["quiz_id"]))
    st.button("Go to Home", width="stretch", on_click=go, args=("home",))


def review_html(detail):
    out = []
    for n, d in enumerate(detail, 1):
        lines = ""
        for k, option in enumerate(d["o"]):
            css = "q-good" if k == d["c"] else "q-bad" if k == d["a"] else ""
            note = " ✓ Correct" if k == d["c"] else " ✗" if k == d["a"] else ""
            note += " (your answer)" if k == d["a"] else ""
            lines += f'<div class="q-opt {css}">{"ABCD"[k]}. {esc(option)}<b>{note}</b></div>'
        skipped = '<div class="q-meta">Not answered</div>' if d["a"] is None else ""
        why = f'<div class="q-meta" style="margin-top:8px">💡 {esc(d["e"])}</div>' if d["e"] else ""
        out.append(f'<div class="q-rev"><div class="q-name" style="white-space:pre-wrap">{n}. {esc(d["q"])}</div>'
                   f'{skipped}{lines}{why}</div>')
    return "".join(out)


def review_page(user):
    r = one("SELECT * FROM results WHERE id=? AND user_id=?", st.session_state.get("result_id", ""), user["id"])
    if not r:
        go("home")
        st.rerun()
    st.header("Review Answers")
    st.html(review_html(json.loads(r["detail"])))
    st.button("Back to result", type="primary", width="stretch", on_click=go, args=("result",))


def leaderboard_page(user):
    st.header("Leaderboard")
    st.caption("Top Performers")
    period = st.radio("Period", ["Weekly", "Monthly", "All Time"], horizontal=True, label_visibility="collapsed")
    board = leaderboard(period)
    if not board:
        st.info("No XP earned in this period yet. Play a quiz and take the first place!")
        return
    pods = ""
    for spot, height, color, medal in ((1, 92, "#64748B", "🥈"), (0, 124, "#4F46E5", "👑"), (2, 70, "#9A3412", "🥉")):
        if spot < len(board):
            b = board[spot]
            pods += (f'<div><div style="font-size:1.5rem">{medal}</div><span class="q-av">{initials(b["name"])}</span>'
                     f'<div>{esc(b["name"])}{" (You)" if b["id"] == user["id"] else ""}</div>'
                     f'<div class="q-meta">{b["xp"]:,} XP</div>'
                     f'<div class="q-step" style="height:{height}px;background:{color}">{b["rank"]}</div></div>')
    st.html(f'<div class="q-pod">{pods}</div>')
    listed = board[3:10] + [b for b in board[10:] if b["id"] == user["id"]]
    st.html("".join(
        f'<div class="q-row {"q-me" if b["id"] == user["id"] else ""}"><b>{b["rank"]}</b>'
        f'<span class="q-av">{initials(b["name"])}</span><div>{esc(b["name"])}'
        f'{" - You" if b["id"] == user["id"] else ""}<div class="q-meta">{esc(b["class_name"])}</div></div>'
        f'<div style="text-align:right"><b>{b["xp"]:,} XP</b><div class="q-meta">{b["score"]}%</div></div></div>'
        for b in listed) or "<div></div>")


def profile_page(user):
    st.html(f'<div class="q-mid"><span class="q-av" style="width:76px;height:76px;font-size:1.6rem">'
            f'{initials(user["name"])}</span><div class="q-big">{esc(user["name"])}</div>'
            f'<div class="q-meta">{esc(user["email"])} {("• " + esc(user["class_name"])) if user["class_name"] else ""}'
            f'</div></div>')
    s = user_stats(user["id"])
    stats_row([("Total XP", f"{s['xp']:,}"), ("Quizzes", s["taken"]), ("Accuracy", f"{s['accuracy']}%"),
               ("Day streak", live_streak(user))])
    st.subheader("My results")
    history = rows("SELECT id, quiz_title, score, xp, submitted_at FROM results WHERE user_id=? "
                   "ORDER BY submitted_at DESC LIMIT 20", user["id"])
    if not history:
        st.info("You have not taken a quiz yet.")
    for r in history:
        st.button(f"{md(r['quiz_title'])}  •  {md(format(r['score'], 'g'))}%  •  {r['xp']} XP  •  "
                  f"{md(when(r['submitted_at']))}", key=f"res_{r['id']}", width="stretch",
                  on_click=go, args=("result",), kwargs={"result_id": r["id"]})
    with st.expander("Edit profile"):
        with st.form("profile"):
            name = st.text_input("Name", user["name"], max_chars=60)
            options = CLASSES if user["class_name"] in CLASSES else [user["class_name"]] + CLASSES
            class_name = st.selectbox("Class", options, index=options.index(user["class_name"]))
            if st.form_submit_button("Save", type="primary"):
                name = " ".join(name.split())
                if len(name) < 2:
                    st.error("Enter your name.")
                else:
                    execute("UPDATE users SET name=?, class_name=? WHERE id=?", name, class_name, user["id"])
                    flash("Profile saved.")
                    st.rerun()
    if user["pw"]:
        with st.expander("Change password"):
            with st.form("password", clear_on_submit=True):
                old = st.text_input("Current password", type="password", max_chars=200)
                new = st.text_input("New password (8 or more characters)", type="password", max_chars=200)
                if st.form_submit_button("Change", type="primary"):
                    if not check_pw(old, user["pw"]):
                        st.error("Current password is wrong.")
                    elif len(new) < 8:
                        st.error("Password must be at least 8 characters.")
                    else:
                        with tx() as run:
                            run("UPDATE users SET pw=? WHERE id=?", hash_pw(new), user["id"])
                            run("DELETE FROM tokens WHERE user_id=?", user["id"])
                        st.success("Password changed.")
    if user["role"] != "student":
        st.button("Open admin panel", key="cta_admin", type="primary", width="stretch",
                  on_click=lambda: st.session_state.update(student_view=False))
    st.button("Log out", width="stretch", on_click=log_out)


def bottom_nav():
    page = st.session_state.page
    with st.container(key="row_nav"):
        tabs = [("🏠 Home", "home"), ("📝 Quiz", "quizzes"), ("🏆 Leaderboard", "board"), ("👤 Profile", "profile")]
        for col, (label, target) in zip(st.columns(4), tabs):
            col.button(label, key=f"nav_{target}", width="stretch", type="primary" if page == target else "secondary",
                       on_click=go, args=(target,))


# ------------------------------------------------------------------ admin panel
def confirm(label, key, action, *args):
    """A dangerous button that needs a tick first."""
    sure = st.checkbox("Yes, I am sure", key=f"sure_{key}")
    if st.button(label, key=f"do_{key}", disabled=not sure):
        action(*args)
        st.rerun()


def admin_dashboard(user):
    own = "" if user["role"] == "admin" else " AND r.quiz_id IN (SELECT id FROM quizzes WHERE created_by=?)"
    args = () if user["role"] == "admin" else (user["id"],)
    start = day_start(today())
    mine = staff_quizzes(user)
    items = [("Active quizzes", sum(q["status"] == "published" for q in mine)),
             ("Attempts today", one("SELECT COUNT(*) AS n FROM results r WHERE r.submitted_at>=?" + own, start, *args)["n"])]
    if user["role"] == "admin":
        items.insert(0, ("Total students", one("SELECT COUNT(*) AS n FROM users WHERE role='student'")["n"]))
        items.append(("Active users today",
                      one("SELECT COUNT(*) AS n FROM users WHERE last_seen>=? AND role='student'", start)["n"]))
    stats_row(items)
    left, right = st.columns(2)
    with left:
        st.subheader("Attempts, last 14 days")
        days = [today() - timedelta(days=n) for n in range(13, -1, -1)]
        found = rows("SELECT r.submitted_at FROM results r WHERE r.submitted_at>=?" + own, day_start(days[0]), *args)
        counts = {d: 0 for d in days}
        for f in found:
            d = datetime.fromtimestamp(f["submitted_at"], TZ).date()
            if d in counts:
                counts[d] += 1
        st.bar_chart(pd.DataFrame({"Attempts": list(counts.values())},
                                  index=pd.to_datetime([str(d) for d in days])), color="#4F46E5")
    with right:
        st.subheader("Top categories")
        top = rows("SELECT c.title, COUNT(*) AS attempts, AVG(r.score) AS score FROM results r "
                   "JOIN categories c ON c.id=r.category_id WHERE 1=1" + own +
                   " GROUP BY c.title ORDER BY AVG(r.score) DESC", *args)
        if top:
            st.dataframe(pd.DataFrame([{"Category": t["title"], "Average score %": round(float(t["score"]), 1),
                                        "Attempts": t["attempts"]} for t in top]), hide_index=True)
        else:
            st.info("No attempts yet.")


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


def category_form(cat):
    c = cat or {"id": "new", "title": "", "icon": "📘", "image": "", "sort_order": 1, "active": 1}
    with st.form(f"cat_{c['id']}", clear_on_submit=not cat):
        title = st.text_input("Title", c["title"], max_chars=60)
        a, b = st.columns(2)
        icon = a.text_input("Icon (emoji)", c["icon"], max_chars=8)
        order = b.number_input("Display order", 0, 999, int(c["sort_order"]))
        upload = st.file_uploader("Icon image (optional)", type=["png", "jpg", "jpeg", "webp"])
        drop = st.checkbox("Remove icon image") if c["image"] else False
        active = st.checkbox("Active", bool(c["active"]))
        sent = st.form_submit_button("Save category", type="primary")
    if not sent:
        return
    image, error = icon_data(upload) if upload else ("" if drop else c["image"], None)
    if not title.strip():
        error = "Enter a title."
    if error:
        st.error(error)
        return
    values = (title.strip(), icon.strip() or "📘", image, int(order), int(active))
    if cat:
        execute("UPDATE categories SET title=?, icon=?, image=?, sort_order=?, active=? WHERE id=?", *values, cat["id"])
    else:
        execute("INSERT INTO categories(title, icon, image, sort_order, active, id) VALUES(?,?,?,?,?,?)", *values, new_id())
    flash("Category saved.")
    st.rerun()


def admin_categories(user):
    with st.expander("➕ New category"):
        category_form(None)
    for c in rows("SELECT c.*, (SELECT COUNT(*) FROM quizzes q WHERE q.category_id=c.id) AS quizzes FROM categories c "
                  "ORDER BY c.sort_order, c.title"):
        with st.expander(f"{c['icon']} {md(c['title'])} ({c['quizzes']} quizzes){'' if c['active'] else ' - inactive'}"):
            category_form(c)
            if c["quizzes"]:
                st.caption("To delete this category, first move or delete its quizzes.")
            else:
                confirm("Delete category", f"cat_{c['id']}", execute, "DELETE FROM categories WHERE id=?", c["id"])


def quiz_form(user, quiz):
    cats = rows("SELECT id, title FROM categories ORDER BY sort_order, title")
    if not cats:
        st.info("Create a category first.")
        return
    q = quiz or {"id": "new", "title": "", "category_id": cats[0]["id"], "question_count": 10, "minutes": 10,
                 "difficulty": "Easy", "randomize": 1, "negative": 0}
    names = {c["id"]: c["title"] for c in cats}
    ids = list(names)
    with st.form(f"quiz_{q['id']}", clear_on_submit=not quiz):
        title = st.text_input("Title", q["title"], max_chars=100)
        a, b = st.columns(2)
        cat = a.selectbox("Category", ids, index=ids.index(q["category_id"]) if q["category_id"] in ids else 0,
                          format_func=lambda i: names.get(i, "?"))
        level = b.selectbox("Difficulty", LEVELS, index=LEVELS.index(q["difficulty"]))
        size = a.selectbox("Questions per quiz", QUIZ_SIZES, index=QUIZ_SIZES.index(q["question_count"]))
        minutes = b.number_input("Time limit (minutes)", 1, 300, int(q["minutes"]))
        mix = st.checkbox("Randomize questions", bool(q["randomize"]))
        minus = st.checkbox(f"Negative marking (-{NEGATIVE_MARK} per wrong answer)", bool(q["negative"]))
        sent = st.form_submit_button("Save quiz", type="primary")
    if not sent:
        return
    if not title.strip():
        st.error("Enter a title.")
        return
    values = (title.strip(), cat, level, int(size), int(minutes), int(mix), int(minus))
    if quiz:
        execute("UPDATE quizzes SET title=?, category_id=?, difficulty=?, question_count=?, minutes=?, randomize=?, "
                "negative=? WHERE id=?", *values, quiz["id"])
        flash("Quiz moved to draft: it needs more questions." if unpublish_if_short(quiz["id"]) else "Quiz saved.")
    else:
        execute("INSERT INTO quizzes(title, category_id, difficulty, question_count, minutes, randomize, negative, id, "
                "created_by, created_at) VALUES(?,?,?,?,?,?,?,?,?,?)", *values, new_id(), user["id"], now())
        flash("Quiz saved as draft. Now add questions in Question Bank.")
    st.rerun()


def delete_quiz(quiz_id):
    with tx() as run:
        run("DELETE FROM questions WHERE quiz_id=?", quiz_id)
        run("DELETE FROM quizzes WHERE id=?", quiz_id)
    flash("Quiz deleted. Students keep their old results.")


def set_status(user, quiz_id, status):
    quiz = one("SELECT * FROM quizzes WHERE id=?", quiz_id)
    if not can_edit(user, quiz):
        return
    if status == "published" and bank_size(quiz_id) < quiz["question_count"]:
        flash(f"Add at least {quiz['question_count']} questions before publishing.")
        return
    execute("UPDATE quizzes SET status=? WHERE id=?", status, quiz_id)
    flash("Quiz published." if status == "published" else "Quiz moved to draft.")


def admin_quizzes(user):
    with st.expander("➕ New quiz"):
        quiz_form(user, None)
    quizzes = staff_quizzes(user)
    if not quizzes:
        st.info("You have no quizzes yet.")
    for q in quizzes:
        live = q["status"] == "published"
        with st.expander(f"{'🟢' if live else '⚪'} {md(q['title'])} - {md(q['category'] or 'No category')} - "
                         f"{q['bank']} in bank, {q['question_count']} per quiz"):
            st.button("Unpublish" if live else "Publish", key=f"pub_{q['id']}", type="primary", on_click=set_status,
                      args=(user, q["id"], "draft" if live else "published"))
            quiz_form(user, q)
            confirm("Delete quiz", f"quiz_{q['id']}", delete_quiz, q["id"])


def pick_quiz(user, key):
    quizzes = {q["id"]: q for q in staff_quizzes(user)}
    if not quizzes:
        st.info("Create a quiz first.")
        return None
    picked = st.selectbox("Quiz", list(quizzes), key=key,
                          format_func=lambda i: f"{quizzes[i]['title']} ({quizzes[i]['status']})" if i in quizzes else "?")
    return quizzes.get(picked)


def question_form(quiz_id, item):
    q = item or {"id": "new", "question": "", "options": '["","","",""]', "correct": 0, "explanation": ""}
    options = json.loads(q["options"])
    with st.form(f"q_{q['id']}", clear_on_submit=False):
        ver = st.session_state.get("new_q", 0) if not item else 0
        key = f"{q['id']}_{ver}"
        text = st.text_area("Question", q["question"], max_chars=2000, key=f"qt_{key}")
        filled = [st.text_input(f"Option {'ABCD'[n]}", options[n], max_chars=500, key=f"q{n}_{key}") for n in range(4)]
        right = st.radio("Correct option", list("ABCD"), index=q["correct"], horizontal=True, key=f"qc_{key}")
        why = st.text_area("Explanation (optional)", q["explanation"], max_chars=2000, key=f"qe_{key}")
        sent = st.form_submit_button("Save question", type="primary")
    if not sent:
        return
    clean, error = clean_question(text, filled, right, why)
    if error:
        st.error(f"Please check: {error}.")
        return
    if item:
        execute("UPDATE questions SET question=?, options=?, correct=?, explanation=? WHERE id=?",
                clean[0], json.dumps(clean[1]), clean[2], clean[3], item["id"])
    else:
        add_questions(quiz_id, [clean])
        st.session_state.new_q = ver + 1  # fresh empty form
    flash("Question saved.")
    st.rerun()


def delete_question(question_id, quiz_id):
    execute("DELETE FROM questions WHERE id=?", question_id)
    flash("Question deleted. The quiz is now a draft: it needs more questions."
          if unpublish_if_short(quiz_id) else "Question deleted.")


def admin_questions(user):
    quiz = pick_quiz(user, "bank_quiz")
    if not quiz:
        return
    st.caption(f"{quiz['bank']} questions in the bank. The quiz shows {quiz['question_count']}.")
    with st.expander("➕ Add one question"):
        question_form(quiz["id"], None)
    with st.expander("📥 Bulk import (CSV or Excel)"):
        st.write("Use these columns: " + ", ".join(f"`{c}`" for c in COLUMNS) + ". Write A, B, C or D in `correct`.")
        sample = pd.DataFrame([["What is 2 + 2?", "3", "4", "5", "6", "B", "2 + 2 = 4"]], columns=COLUMNS)
        st.download_button("Download template", sample.to_csv(index=False).encode("utf-8-sig"),
                           "qwizly_template.csv", "text/csv")
        ver = st.session_state.get("import_no", 0)
        upload = st.file_uploader("Question file", type=["csv", "xlsx"], key=f"bulk_{quiz['id']}_{ver}")
        if upload:
            good, problems = read_bulk(upload.name, upload.getvalue())
            if problems:
                st.warning(f"{len(problems)} problem(s). These rows will be skipped:\n\n" +
                           "\n".join(f"- {md(p)}" for p in problems[:15]))
            if good:
                st.dataframe(pd.DataFrame([{"Question": g[0], "Correct answer": g[1][g[2]]} for g in good]),
                             hide_index=True)
                if st.button(f"Import {len(good)} questions", type="primary"):
                    add_questions(quiz["id"], good)
                    st.session_state.import_no = ver + 1
                    flash(f"{len(good)} questions imported.")
                    st.rerun()
    bank = rows("SELECT * FROM questions WHERE quiz_id=? ORDER BY pos, id", quiz["id"])
    pages = max(1, -(-len(bank) // 20))
    page = st.number_input("Page", 1, pages, 1, key=f"bankpage_{quiz['id']}_{pages}") if pages > 1 else 1
    for n, item in enumerate(bank[(page - 1) * 20:page * 20], (page - 1) * 20 + 1):
        with st.expander(f"{n}\\. {md(item['question'][:110])}"):
            question_form(quiz["id"], item)
            confirm("Delete question", f"q_{item['id']}", delete_question, item["id"], quiz["id"])


def admin_results(user):
    quiz = pick_quiz(user, "result_quiz")
    if not quiz:
        return
    found = rows("SELECT u.name, u.class_name, r.score, r.correct, r.wrong, r.skipped, r.seconds, r.submitted_at "
                 "FROM results r JOIN users u ON u.id=r.user_id WHERE r.quiz_id=? ORDER BY r.submitted_at DESC", quiz["id"])
    if not found:
        st.info("Nobody has taken this quiz yet.")
        return
    stats_row([("Attempts", len(found)), ("Average score", f"{sum(f['score'] for f in found) / len(found):.0f}%"),
               ("Best score", f"{max(f['score'] for f in found):g}%")])
    df = pd.DataFrame([{"Student": f["name"], "Class": f["class_name"], "Score %": f["score"], "Correct": f["correct"],
                        "Wrong": f["wrong"], "Skipped": f["skipped"], "Time": clock(f["seconds"]),
                        "Submitted": when(f["submitted_at"])} for f in found])
    st.dataframe(df, hide_index=True)
    st.download_button("Download CSV", csv_bytes(df), "qwizly_results.csv", "text/csv")


def reset_weekly():
    execute("INSERT INTO settings(k, v) VALUES('weekly_reset', ?) ON CONFLICT(k) DO UPDATE SET v=excluded.v", str(now()))
    flash("Weekly leaderboard was reset. Total XP is not changed.")


def delete_user(uid, admin_id):
    with tx() as run:
        for table in ("results", "attempts", "tokens"):
            run(f"DELETE FROM {table} WHERE user_id=?", uid)
        run("UPDATE quizzes SET created_by=? WHERE created_by=?", admin_id, uid)
        run("DELETE FROM users WHERE id=?", uid)
    flash("User deleted.")


def set_role(uid, role):
    execute("UPDATE users SET role=? WHERE id=?", role, uid)
    flash("Role changed.")


def toggle_ban(uid, banned):
    execute("UPDATE users SET banned=? WHERE id=?", banned, uid)
    flash("User banned." if banned else "User unbanned.")


def admin_users(user):
    with st.expander("🔄 Weekly leaderboard reset"):
        st.write("The weekly board restarts by itself every Monday. Use this to restart it now.")
        confirm("Reset weekly leaderboard", "weekly", reset_weekly)
    a, b = st.columns(2)
    word = a.text_input("Search by name, email or class").strip().lower()
    role = b.selectbox("Show", ["All", "student", "teacher", "admin"])
    like = f"%{word}%"
    found = rows("SELECT * FROM users WHERE (LOWER(name) LIKE ? OR email LIKE ? OR LOWER(class_name) LIKE ?) "
                 "AND (?='All' OR role=?) ORDER BY created_at DESC LIMIT 100", like, like, like, role, role)
    st.caption(f"{len(found)} user(s) shown" + (". Search to find others." if len(found) == 100 else ""))
    if not found:
        return
    st.dataframe(pd.DataFrame([{"Name": u["name"], "Email": u["email"], "Class": u["class_name"], "Role": u["role"],
                                "Status": "Banned" if u["banned"] else "Active", "Joined": when(u["created_at"])}
                               for u in found]), hide_index=True)
    people = {u["id"]: u for u in found}
    picked = st.selectbox("Manage user", list(people), index=None, placeholder="Choose a user", key="manage",
                          format_func=lambda i: f"{people[i]['name']} - {people[i]['email']}" if i in people else "?")
    if picked not in people:
        return
    u = people[picked]
    s = user_stats(picked)
    stats_row([("Total XP", f"{s['xp']:,}"), ("Quizzes", s["taken"]), ("Accuracy", f"{s['accuracy']}%")])
    history = rows("SELECT quiz_title, score, xp, submitted_at FROM results WHERE user_id=? ORDER BY submitted_at DESC "
                   "LIMIT 200", picked)
    if history:
        st.dataframe(pd.DataFrame([{"Quiz": h["quiz_title"], "Score %": h["score"], "XP": h["xp"],
                                    "Date": when(h["submitted_at"])} for h in history]), hide_index=True)
    if picked == user["id"]:
        st.info("This is your own account, so ban, role and delete are off.")
        return
    st.button("Unban user" if u["banned"] else "Ban user", on_click=toggle_ban, args=(picked, 0 if u["banned"] else 1))
    roles = ["student", "teacher", "admin"]
    new_role = st.selectbox("Role", roles, index=roles.index(u["role"]), key=f"role_{picked}")
    st.button("Save role", disabled=new_role == u["role"], on_click=set_role, args=(picked, new_role))
    with st.form(f"newpw_{picked}", clear_on_submit=True):
        password = st.text_input("Set a new password for this user", type="password", max_chars=200)
        if st.form_submit_button("Set password"):
            if len(password) < 8:
                st.error("Password must be at least 8 characters.")
            else:
                with tx() as run:
                    run("UPDATE users SET pw=?, fails=0, locked_until=0 WHERE id=?", hash_pw(password), picked)
                    run("DELETE FROM tokens WHERE user_id=?", picked)
                st.success("Password set.")
    confirm("Delete user and all results", f"user_{picked}", delete_user, picked, user["id"])


def admin_panel(user):
    st.html(f'<div class="q-top">{logo(40)} Qwizly {"Admin" if user["role"] == "admin" else "Teacher"} Panel</div>')
    sections = {"Dashboard": admin_dashboard, "Quizzes": admin_quizzes, "Question Bank": admin_questions,
                "Results": admin_results}
    if user["role"] == "admin":
        sections.update({"Categories": admin_categories, "Users & Leaderboard": admin_users})
    with st.container(key="row_top"):
        a, b = st.columns(2)
        a.button("Student view", width="stretch", on_click=lambda: st.session_state.update(student_view=True, page="home"))
        b.button("Log out", width="stretch", on_click=log_out)
    if user["role"] == "admin" and not secret("DATABASE_URL"):
        st.warning("Data is saved in a temporary file. On Streamlit Cloud it is lost when the app restarts. "
                   "Add DATABASE_URL in the app secrets before real students join.")
    section = st.radio("Section", list(sections), horizontal=True, label_visibility="collapsed", key="section")
    sections[section](user)


# ------------------------------------------------------------------ start
def main():
    ss = st.session_state
    use_light_theme()
    try:
        init_db(secret("DATABASE_URL"), str(secret("ADMIN_EMAIL")), str(secret("ADMIN_PASSWORD")))
        user = current_user()
    except Exception as error:
        print("Qwizly database error:", type(error).__name__, error)
        st.error("The database is not reachable. App owner: check DATABASE_URL in the secrets and the app logs.")
        st.stop()
    ss.setdefault("page", "home")
    staff = bool(user) and user["role"] in ("admin", "teacher") and not ss.get("student_view")
    width = 1100 if staff else 720 if user else 460
    st.html(CSS.replace("__WIDTH__", str(width)))
    if not ss.get("splash_done"):
        ss.splash_done = True
        st.html(f'<div class="q-splash">{logo(120)}<b>Qwizly</b><span>Learn. Play. Win.</span>'
                f'<div class="q-load"><i></i></div></div>')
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
                   "review": review_page, "board": leaderboard_page, "profile": profile_page}
        screens.get(ss.page, home_page)(user)
        if ss.page != "play":
            bottom_nav()


main()
