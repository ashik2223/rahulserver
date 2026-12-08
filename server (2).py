#!/usr/bin/env python3
"""RG Ratul Server v9 — রিলে সার্ভার: মেসেজ সার্ভারে জমা থাকে না।
মেসেজ/মিডিয়া শুধু পৌঁছানো পর্যন্ত কিউ-তে থাকে; অ্যাপ পেয়ে ACK দিলেই সার্ভার থেকে মুছে যায়।
অ্যাপ প্রতি ০.৩ সেকেন্ডে /sync করে — নতুন মেসেজ, পড়া-চিহ্ন, মোছা, অনলাইন, প্রোফাইল, সেটিংস, কোর্স/নোটিশ সব একসাথে আসে।
চ্যাট ইতিহাস থাকে ব্যবহারকারীর ফোনে। অ্যাডমিন সব মুছে জায়গা ফাঁকা করতে পারে।
শুধু Python-এর বিল্ট-ইন লাইব্রেরি; কিছু ইনস্টল লাগে না।

চালানো:          python server.py
ডোমেন সেট:        ব্রাউজারে  https://আপনার-ডোমেন/setup  খুলে অ্যাডমিন পাসওয়ার্ড দিন (একবারই; পরে বদলানো যায়)
অ্যাডমিন পাসওয়ার্ড বদল:  python server.py --hash-password   (যে লাইন দেবে তা পরিবেশ-চলকে বসান)
পরিবেশ-চলক:     PORT, DB_PATH, MEDIA_DIR, ADMIN_FILE (ঐচ্ছিক; ADMIN_SALT/ADMIN_HASH-ও চলে)
অ্যাডমিন পাসওয়ার্ড শুধু এই সার্ভারে থাকে (admin_cred.json, হ্যাশ করা)। বদলাতে: অ্যাপের অ্যাডমিন প্যানেল > Settings > Change admin password, অথবা  python server.py --set-admin-password

নিরাপত্তা: সব অনুমতি-যাচাই সার্ভারে হয়। অ্যাপের কোড বদলালেও সার্ভারের নিয়ম ভাঙা যায় না।
অ্যাডমিন পাসওয়ার্ড কোডে সরাসরি লেখা নেই, শুধু PBKDF2 হ্যাশ আছে।
"""
import base64
import getpass
import hashlib
import hmac
import json
import os
import re
import secrets
import shutil
import sqlite3
import sys
import threading
import time
import mimetypes
import unicodedata
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, unquote, urlparse


def cut(s, n):
    """Cut text to at most n characters WITHOUT splitting a letter.
    In Bengali one visible letter (e.g. ক্ষ, স্ত্রী, কৌ) is several code points; a plain s[:n] could cut it in half
    and the leftover would show as a broken shape. Marks, joiners and the letter after a hasanta stay with their base."""
    s = "" if s is None else str(s)
    if len(s) <= n:
        return s
    i = n
    while 0 < i < len(s):
        ch, prev = s[i], s[i - 1]
        try:
            glued = (unicodedata.category(ch)[0] == "M" or ch in "\u200c\u200d" or prev == "\u200d"
                     or unicodedata.combining(prev) == 9)
        except Exception:
            glued = False
        if not glued:
            break
        i -= 1
    return s[:i]


VERSION = 9
try:
    PORT = int(os.environ.get("PORT", "8087"))
except ValueError:                    # PORT ভুল লেখা থাকলে সার্ভার বন্ধ না হয়ে ৮০০০-এ চলবে
    PORT = 8087
DB_PATH = os.environ.get("DB_PATH", "chat.db")
MEDIA_DIR = os.environ.get("MEDIA_DIR", "media")

# ---- Admin password: lives ONLY on this server (as a salted hash, never the password itself).
# Priority: admin_cred.json (created by the Admin Panel / --set-admin-password) > ADMIN_SALT+ADMIN_HASH env vars > legacy default.
_LEGACY_SALT = "6570afa1758f7d5015df5f84ec81db37"
_LEGACY_HASH = "22070f3304f36c07315a2f51cfe7c095a48e973580bf9ca3cb89418b2adcf05d"
ADMIN_ROUNDS = 400_000
ADMIN_FILE = os.environ.get("ADMIN_FILE") or os.path.join(os.path.dirname(os.path.abspath(DB_PATH)), "admin_cred.json")

MAX_TEXT, MAX_BODY, MAX_AVATAR, MAX_AVATAR_BODY, LIMIT_MSGS = 2000, 30000, 200_000, 300_000, 200
PBKDF_ROUNDS = 200_000
ADMIN_TTL = 8 * 3600
LAST_SEEN_MAX = 24 * 60     # ২৪ মিনিটের বেশি পুরনো হলে "Was online N minutes ago" না দেখিয়ে শুধু Offline
HEARTBEAT_SECS = 180        # প্রতি ৩ মিনিটে সার্ভার নিজেকে ছুঁয়ে জাগিয়ে রাখে
ONLINE_SECS = 15          # অ্যাপ বা ব্যাকগ্রাউন্ড সার্ভিস (ডাটা অন থাকলে) এর মধ্যে একবার সার্ভারকে ছুঁলেই অনলাইন
MIN_FREE_BYTES = 150 * 1024 * 1024

DEFAULTS = {
    "registration_open": "1", "maintenance": "0", "media_enabled": "1",
    "max_image_mb": "8", "max_video_mb": "500", "max_file_mb": "500", "user_quota_mb": "1000",
    "queue_ttl_days": "30", "min_version": "0", "notice": "", "log_days": "30",
}

_lock = threading.Lock()
_hits, _typing, _seen_w, _fails = {}, {}, {}, {}


# ------------------------------------------------------------------ database
def db():
    c = sqlite3.connect(DB_PATH, timeout=20, isolation_level=None)
    c.row_factory = sqlite3.Row
    c.execute("PRAGMA journal_mode=WAL")
    c.execute("PRAGMA foreign_keys=OFF")
    return c


def add_col(c, table, col, ddl):
    try:
        c.execute(f"ALTER TABLE {table} ADD COLUMN {col} {ddl}")
    except sqlite3.OperationalError:
        pass


def init_db():
    os.makedirs(MEDIA_DIR, exist_ok=True)
    c = db()
    c.executescript("""
    CREATE TABLE IF NOT EXISTS users(phone TEXT PRIMARY KEY, name TEXT NOT NULL, salt TEXT NOT NULL,
        pw TEXT NOT NULL, created INTEGER NOT NULL);
    CREATE TABLE IF NOT EXISTS sessions(th TEXT PRIMARY KEY, phone TEXT NOT NULL, created INTEGER NOT NULL);
    CREATE TABLE IF NOT EXISTS admin_sessions(th TEXT PRIMARY KEY, created INTEGER NOT NULL, ip TEXT);
    CREATE TABLE IF NOT EXISTS messages(id INTEGER PRIMARY KEY AUTOINCREMENT, sender TEXT NOT NULL,
        receiver TEXT NOT NULL, text TEXT NOT NULL, ts INTEGER NOT NULL);
    CREATE INDEX IF NOT EXISTS ix_sr ON messages(sender, receiver);
    CREATE INDEX IF NOT EXISTS ix_rs ON messages(receiver, sender);
    CREATE TABLE IF NOT EXISTS avatars(phone TEXT PRIMARY KEY, img BLOB NOT NULL);
    CREATE TABLE IF NOT EXISTS media(id INTEGER PRIMARY KEY AUTOINCREMENT, owner TEXT NOT NULL, kind TEXT NOT NULL,
        mime TEXT NOT NULL, size INTEGER NOT NULL, name TEXT NOT NULL, path TEXT NOT NULL, thumb BLOB, ts INTEGER NOT NULL);
    CREATE TABLE IF NOT EXISTS contacts(owner TEXT NOT NULL, phone TEXT NOT NULL, alias TEXT NOT NULL DEFAULT '',
        ts INTEGER NOT NULL, PRIMARY KEY(owner, phone));
    CREATE TABLE IF NOT EXISTS blocks(owner TEXT NOT NULL, phone TEXT NOT NULL, ts INTEGER NOT NULL,
        PRIMARY KEY(owner, phone));
    CREATE TABLE IF NOT EXISTS posts(id INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT NOT NULL, title TEXT NOT NULL,
        body TEXT NOT NULL DEFAULT '', media_id INTEGER NOT NULL DEFAULT 0, pinned INTEGER NOT NULL DEFAULT 0,
        ts INTEGER NOT NULL);
    CREATE TABLE IF NOT EXISTS reports(id INTEGER PRIMARY KEY AUTOINCREMENT, reporter TEXT NOT NULL, target TEXT NOT NULL,
        message_id INTEGER NOT NULL DEFAULT 0, media_id INTEGER NOT NULL DEFAULT 0, reason TEXT NOT NULL DEFAULT '',
        snapshot TEXT NOT NULL DEFAULT '', status TEXT NOT NULL DEFAULT 'open', ts INTEGER NOT NULL);
    CREATE TABLE IF NOT EXISTS queue(id INTEGER PRIMARY KEY AUTOINCREMENT, to_phone TEXT NOT NULL, frm TEXT NOT NULL,
        kind TEXT NOT NULL, uid TEXT NOT NULL DEFAULT '', data TEXT NOT NULL DEFAULT '{}',
        media_id INTEGER NOT NULL DEFAULT 0, ts INTEGER NOT NULL);
    CREATE INDEX IF NOT EXISTS ix_q_to ON queue(to_phone, id);
    CREATE INDEX IF NOT EXISTS ix_q_uid ON queue(to_phone, uid);
    CREATE TABLE IF NOT EXISTS mlog(id INTEGER PRIMARY KEY AUTOINCREMENT, uid TEXT NOT NULL, sender TEXT NOT NULL,
        receiver TEXT NOT NULL, kind TEXT NOT NULL DEFAULT 'text', text TEXT NOT NULL DEFAULT '', fname TEXT NOT NULL DEFAULT '',
        ts INTEGER NOT NULL, edited INTEGER NOT NULL DEFAULT 0, deleted INTEGER NOT NULL DEFAULT 0);
    CREATE UNIQUE INDEX IF NOT EXISTS ix_ml_uid ON mlog(sender, uid);
    CREATE INDEX IF NOT EXISTS ix_ml_pair ON mlog(sender, receiver, id);
    CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value TEXT NOT NULL);
    CREATE TABLE IF NOT EXISTS audit(id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL, action TEXT NOT NULL,
        detail TEXT NOT NULL DEFAULT '', ip TEXT NOT NULL DEFAULT '');
    """)
    for col, ddl in (("font", "TEXT NOT NULL DEFAULT 'default'"), ("av", "INTEGER NOT NULL DEFAULT 0"),
                     ("last_seen", "INTEGER NOT NULL DEFAULT 0"), ("banned", "INTEGER NOT NULL DEFAULT 0"),
                     ("verified", "INTEGER NOT NULL DEFAULT 0"), ("about", "TEXT NOT NULL DEFAULT ''")):
        add_col(c, "users", col, ddl)
    for col, ddl in (("kind", "TEXT NOT NULL DEFAULT 'text'"), ("media_id", "INTEGER NOT NULL DEFAULT 0"),
                     ("read_ts", "INTEGER NOT NULL DEFAULT 0")):
        add_col(c, "messages", col, ddl)          # পুরনো v3 টেবিল — শুধু মোছার জন্য রাখা
    add_col(c, "reports", "uid", "TEXT NOT NULL DEFAULT ''")
    c.close()


def now():
    return int(time.time())


def S(c, key):
    r = c.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
    return r["value"] if r else DEFAULTS[key]


def Si(c, key):
    try:
        return int(float(S(c, key)))
    except ValueError:
        return int(float(DEFAULTS[key]))


def log(c, action, detail="", ip=""):
    c.execute("INSERT INTO audit(ts,action,detail,ip) VALUES(?,?,?,?)", (now(), action, str(detail)[:300], ip))
    c.execute("DELETE FROM audit WHERE id < (SELECT MAX(id) FROM audit) - 2000")


def vacuum():
    try:
        c = db()
        c.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        c.execute("VACUUM")
        c.close()
    except Exception as e:
        print("vacuum skipped:", e)


def rm_file(path):
    try:
        os.remove(os.path.join(MEDIA_DIR, os.path.basename(path)))
    except OSError:
        pass


def del_media(c, ids):
    for mid in ids:
        r = c.execute("SELECT path FROM media WHERE id=?", (mid,)).fetchone()
        if r:
            rm_file(r["path"])
            c.execute("DELETE FROM media WHERE id=?", (mid,))


def enqueue(c, to, frm, kind, data, uid="", media_id=0):
    cur = c.execute("INSERT INTO queue(to_phone,frm,kind,uid,data,media_id,ts) VALUES(?,?,?,?,?,?,?)",
                    (to, frm, kind, uid, json.dumps(data, ensure_ascii=False), media_id, now()))
    return cur.lastrowid


def media_in_use(c, mid):
    return bool(c.execute("SELECT 1 FROM queue WHERE media_id=?", (mid,)).fetchone()
                or c.execute("SELECT 1 FROM posts WHERE media_id=?", (mid,)).fetchone()
                or c.execute("SELECT 1 FROM reports WHERE media_id=?", (mid,)).fetchone())


def release_media(c, mids):
    """কিউ/পোস্ট/রিপোর্ট কোথাও না লাগলে ফাইল ডিস্ক থেকে মুছে ফেলে।"""
    for m in set(mids):
        if m and not media_in_use(c, m):
            del_media(c, [m])


def log_msg(c, uid, frm, to, kind, text, fname=""):
    """অ্যাডমিনের জন্য ছোট টেক্সট-লগ (মিডিয়া ফাইল নয়, শুধু নাম) — log_days পরে নিজে মুছে যায়।"""
    c.execute("INSERT OR IGNORE INTO mlog(uid,sender,receiver,kind,text,fname,ts) VALUES(?,?,?,?,?,?,?)",
              (uid, frm, to, kind, cut(text, 2000), cut(fname, 80), now()))


def queue_delete(c, where, args):
    mids = [r["media_id"] for r in c.execute(f"SELECT media_id FROM queue WHERE media_id>0 AND ({where})", args)]
    n = c.execute(f"DELETE FROM queue WHERE {where}", args).rowcount
    release_media(c, mids)
    return n


def ack_queue(c, me, ids):
    clean = []
    for i in list(ids)[:300]:
        try:
            clean.append(int(i))
        except (TypeError, ValueError):
            pass
    if clean:
        marks = ','.join('?' * len(clean))
        got = {}
        for r in c.execute(f"SELECT frm,uid FROM queue WHERE to_phone=? AND kind='msg' AND uid!='' AND id IN ({marks})", (me, *clean)):
            got.setdefault(r["frm"], []).append(r["uid"])
        queue_delete(c, f"to_phone=? AND id IN ({marks})", (me, *clean))
        for frm, uids in got.items():      # প্রেরককে জানানো: প্রাপকের ফোনে পৌঁছেছে (✓✓)
            if frm != "admin":
                enqueue(c, frm, me, "dlv", {"uids": uids[:100]})


def sweep_orphans(c):
    """মিডিয়া টেবিলে নেই এমন ফাইল (আধা-আপলোড ইত্যাদি) ডিস্ক থেকে মোছে।"""
    keep = {os.path.basename(r["path"]) for r in c.execute("SELECT path FROM media")}
    try:
        for f in os.listdir(MEDIA_DIR):
            if f not in keep:
                try:
                    os.remove(os.path.join(MEDIA_DIR, f))
                except OSError:
                    pass
    except OSError:
        pass


def purge_messages(c, where, args):
    mids = [r["media_id"] for r in c.execute(f"SELECT media_id FROM messages WHERE media_id>0 AND ({where})", args)]
    c.execute(f"DELETE FROM messages WHERE {where}", args)
    still = {r["media_id"] for r in c.execute("SELECT media_id FROM reports WHERE media_id>0")}
    del_media(c, [m for m in mids if m not in still])
    return len(mids)


def delete_user(c, phone):
    queue_delete(c, "to_phone=? OR frm=?", (phone, phone))
    purge_messages(c, "sender=? OR receiver=?", (phone, phone))
    mids = [r["id"] for r in c.execute("SELECT id FROM media WHERE owner=?", (phone,))]
    del_media(c, mids)
    c.execute("DELETE FROM mlog WHERE sender=? OR receiver=?", (phone, phone))
    for t, col in (("sessions", "phone"), ("avatars", "phone"), ("contacts", "owner"), ("blocks", "owner"),
                   ("users", "phone")):
        c.execute(f"DELETE FROM {t} WHERE {col}=?", (phone,))
    c.execute("DELETE FROM contacts WHERE phone=?", (phone,))
    c.execute("DELETE FROM blocks WHERE phone=?", (phone,))


def cleaner():
    while True:
        time.sleep(3600)
        c = None
        try:
            c = db()
            days = Si(c, "queue_ttl_days")
            if days > 0:        # যে মেসেজ অনেক দিনেও কেউ নেয়নি (অফলাইন) সেগুলো সার্ভার থেকে সরানো
                n = queue_delete(c, "ts < ?", (now() - days * 86400,))
                if n:
                    print(f"{n} undelivered items deleted")
            sweep_orphans(c)
            ld = Si(c, "log_days")
            if ld > 0:
                c.execute("DELETE FROM mlog WHERE ts < ?", (now() - ld * 86400,))
            c.execute("DELETE FROM mlog WHERE id < (SELECT COALESCE(MAX(id),0) FROM mlog) - 300000")
            c.execute("DELETE FROM sessions WHERE created < ?", (now() - 90 * 86400,))
            c.execute("DELETE FROM queue WHERE kind='call' AND ts < ?", (now() - 120,))     # ২ মিনিটের পুরনো কল-সিগন্যাল আর কাজে লাগে না
            c.execute("DELETE FROM admin_sessions WHERE created < ?", (now() - ADMIN_TTL,))
            used = {r["media_id"] for r in c.execute("SELECT media_id FROM posts WHERE media_id>0")}
            for r in c.execute("SELECT id FROM media WHERE owner='admin' AND ts < ?", (now() - 86400,)).fetchall():
                if r["id"] not in used:
                    del_media(c, [r["id"]])
            c.close()
            c = None
            vacuum()
        except Exception as e:
            print("cleaner error:", e)
        finally:
            if c is not None:
                try:
                    c.close()
                except Exception:
                    pass



# ------------------------------------------------------------------- লাইভ কল রিলে (শুধু RAM — SSD-তে কিছু লেখা হয় না)
# অডিও ('a') টুকরো প্রাপক নিলেই মুছে যায়; ভিডিও ('v') শুধু সর্বশেষ ফ্রেম থাকে; ২ মিনিটের পুরনো সব নিজে মুছে যায়;
# কল শেষ/প্রত্যাখ্যান হলে ওই কলের পুরো বাফার খালি।
RELAY_TTL = 120                     # সেকেন্ড (২ মিনিট)
RELAY_MAX_BYTES = 24 * 1024 * 1024  # মোট RAM সীমা
MAX_A_CHUNK, MAX_V_CHUNK = 40_000, 150_000
_relay = {}                         # cid -> {"a": phone, "b": phone, "ts": t, "seq": n, "q": {to_phone: [(seq, ts, ch, bytes)]}}
_relay_cv = threading.Condition()


def relay_bytes():
    return sum(len(x[3]) for r in _relay.values() for lst in r["q"].values() for x in lst)


def relay_drop(cid):
    with _relay_cv:
        _relay.pop(cid, None)
        _relay_cv.notify_all()


def relay_purge():
    """২ মিনিটের পুরনো টুকরো ও চুপচাপ কল মুছে ফেলে; চলতি কল যেমন চলছিল চলে।"""
    t = time.time()
    with _relay_cv:
        for cid in list(_relay):
            r = _relay[cid]
            for to in list(r["q"]):
                r["q"][to] = [x for x in r["q"][to] if t - x[1] < RELAY_TTL]
            if t - r["ts"] > RELAY_TTL:
                del _relay[cid]
        _relay_cv.notify_all()


def fast_cleaner():
    while True:
        time.sleep(5)
        try:
            relay_purge()
        except Exception as e:
            print("relay purge error:", e)
        try:
            if int(time.time()) % 15 < 5:        # ~১৫ সেকেন্ডে একবার: ২ মিনিটের পুরনো কল-সিগন্যাল মোছা
                c = db()
                try:
                    c.execute("DELETE FROM queue WHERE kind='call' AND ts < ?", (now() - RELAY_TTL,))
                finally:
                    c.close()
        except Exception as e:
            print("call-signal clean error:", e)


def self_ping():
    """প্রতি ৩ মিনিটে সার্ভার নিজেই নিজের ঠিকানায় ক্লিক করে — ফ্রি হোস্টিং ঘুমিয়ে না পড়ে।"""
    import urllib.request
    time.sleep(20)
    while True:
        urls = []
        try:
            c = db()
            try:
                d = get_domain(c)
            finally:
                c.close()
            if d:
                urls.append(d.rstrip("/") + "/health")
        except Exception:
            pass
        ext = os.environ.get("SELF_URL", "").strip().rstrip("/")
        if ext:
            urls.append(ext + "/health")
        urls.append(f"http://127.0.0.1:{PORT}/health")
        for u in urls:
            try:
                with urllib.request.urlopen(u, timeout=15) as r:
                    r.read(64)
            except Exception as e:
                print("self-ping failed:", u, repr(e)[:80])
        time.sleep(HEARTBEAT_SECS)


# ------------------------------------------------------------------- helpers
def norm_phone(p):
    p = re.sub(r"[\s\-().]", "", str(p or ""))
    if p.startswith("00"):
        p = "+" + p[2:]
    return p if re.fullmatch(r"\+\d{7,15}", p) else None


def hash_pw(pw, salt):
    return hashlib.pbkdf2_hmac("sha256", pw.encode(), bytes.fromhex(salt), PBKDF_ROUNDS).hex()


def tok_hash(t):
    return hashlib.sha256(t.encode()).hexdigest()


def too_many(key, limit, per=60):
    t = time.time()
    with _lock:
        lst = [x for x in _hits.get(key, []) if t - x < per]
        if len(lst) >= limit:
            _hits[key] = lst
            return True
        lst.append(t)
        _hits[key] = lst
        if len(_hits) > 8000:
            _hits.clear()
    return False


def new_session(c, phone):
    t = secrets.token_hex(24)
    c.execute("INSERT INTO sessions VALUES(?,?,?)", (tok_hash(t), phone, now()))
    return t


def admin_cred():
    """-> (salt_hex, hash_hex, source)"""
    try:
        with open(ADMIN_FILE, encoding="utf-8") as fh:
            j = json.load(fh)
        return j["salt"], j["hash"], "file"
    except Exception:
        pass
    if os.environ.get("ADMIN_SALT") and os.environ.get("ADMIN_HASH"):
        return os.environ["ADMIN_SALT"], os.environ["ADMIN_HASH"], "env"
    return _LEGACY_SALT, _LEGACY_HASH, "default"


def admin_ok(pw):
    salt, hh, _ = admin_cred()
    h = hashlib.pbkdf2_hmac("sha256", pw.encode(), bytes.fromhex(salt), ADMIN_ROUNDS).hex()
    return hmac.compare_digest(h, hh)


def set_admin_password(pw):
    salt = secrets.token_hex(16)
    h = hashlib.pbkdf2_hmac("sha256", pw.encode(), bytes.fromhex(salt), ADMIN_ROUNDS).hex()
    tmp = ADMIN_FILE + ".tmp"
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        json.dump({"salt": salt, "hash": h, "rounds": ADMIN_ROUNDS}, fh)
    os.replace(tmp, ADMIN_FILE)
    try:
        os.chmod(ADMIN_FILE, 0o600)
    except OSError:
        pass


def sniff(kind, head, name=""):
    """ফাইলের আসল ধরন যাচাই (এক্সটেনশন বিশ্বাস করা হয় না)। (ok, mime, ext)"""
    if kind == "file":      # যেকোনো ফাইল (পিডিএফ, জিপ, অডিও, ডকুমেন্ট ...) — সবসময় attachment হিসেবে নামে, সার্ভারে চলে না
        ext = re.sub(r"[^A-Za-z0-9]", "", os.path.splitext(unquote(str(name or "")))[1])[:8].lower() or "bin"
        mime = mimetypes.guess_type("x." + ext)[0] or "application/octet-stream"
        return True, mime, ext
    if kind == "image":
        if head.startswith(b"\xff\xd8\xff"):
            return True, "image/jpeg", "jpg"
        if head.startswith(b"\x89PNG\r\n\x1a\n"):
            return True, "image/png", "png"
        if head[:4] == b"RIFF" and head[8:12] == b"WEBP":
            return True, "image/webp", "webp"
    if kind == "video":
        if head[4:8] == b"ftyp":
            return True, "video/mp4", "mp4"
        if head.startswith(b"\x1a\x45\xdf\xa3"):
            return True, "video/webm", "webm"
    return False, "", ""


def safe_name(n):
    n = cut(re.sub(r"[^\w.\- ()\u0980-\u09FF]", "_", unquote(str(n or "file"))), 80)
    return n or "file"


def user_card(u):
    return {"name": u["name"], "font": u["font"], "av": u["av"], "verified": bool(u["verified"]),
            "about": u["about"]}


def online(u):
    return now() - u["last_seen"] < ONLINE_SECS


# ------------------------------------------------------------------- domain
# অ্যাডমিন একবার ডোমেন সেট করলে settings টেবিলে (chat.db) জমা থাকে; রিস্টার্ট/আপডেটেও থাকে।
# ডোমেন বদলাতে চাইলে শুধু অ্যাডমিন (পাসওয়ার্ড দিয়ে) পারে। সেট না করা থাকলে সার্ভার নিজেই ঠিকানা চিনে নেয়।
_HOST_RE = re.compile(r"^(?=.{1,253}$)([a-z0-9]([a-z0-9\-]{0,61}[a-z0-9])?\.)*[a-z0-9]([a-z0-9\-]{0,61}[a-z0-9])?$")


def _is_private_host(h):
    if h == "localhost" or h.endswith(".local"):
        return True
    try:
        import ipaddress
        ip = ipaddress.ip_address(h)
        return ip.is_private or ip.is_loopback or ip.is_link_local
    except ValueError:
        return False


def normalize_domain(raw):
    """যেকোনো ভাবে লেখা ডোমেন (example.com, https://example.com/, server-123.hokas.net:443 ...) -> 'https://host[:port]'।
    খালি দিলে '' (মানে: মুছে ফেলা / অটো)। ভুল হলে None।"""
    t = str(raw or "").strip().strip("\"'").strip()
    if not t:
        return ""
    scheme = "https"
    m = re.match(r"^(https?)://", t, re.I)
    if m:
        scheme = m.group(1).lower()
        t = t[m.end():]
    t = re.split(r"[/?#]", t, 1)[0]                  # পাথ/কোয়েরি ফেলে দেওয়া
    if "@" in t or " " in t:
        return None
    host, port = t, ""
    if t.startswith("["):                            # IPv6
        return None
    if ":" in t:
        host, port = t.rsplit(":", 1)
        if not port.isdigit() or not (0 < int(port) < 65536):
            return None
    host = host.lower().strip(".")
    if not host or not _HOST_RE.match(host):
        return None
    if scheme == "http" and not _is_private_host(host):
        scheme = "https"                             # ইন্টারনেটে শুধু https (অ্যাপও তাই চায়)
    if (scheme == "https" and port == "443") or (scheme == "http" and port == "80"):
        port = ""
    return f"{scheme}://{host}" + (f":{port}" if port else "")


def get_domain(c):
    r = c.execute("SELECT value FROM settings WHERE key='domain'").fetchone()
    return r["value"] if r else ""


def set_domain(c, value):
    if value:
        c.execute("INSERT OR REPLACE INTO settings VALUES('domain',?)", (value,))
    else:
        c.execute("DELETE FROM settings WHERE key='domain'")


SETUP_HTML = """<!doctype html><html lang="bn"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>RG Ratul — সার্ভার সেটআপ</title>
<style>
*{box-sizing:border-box}body{margin:0;font-family:system-ui,'Noto Sans Bengali','Hind Siliguri',Kalpurush,'Segoe UI',Arial,sans-serif;background:#0a0f2c;color:#fff;display:flex;justify-content:center;padding:18px}
.card{width:100%;max-width:460px;background:#151c45;border-radius:16px;padding:18px;margin-top:10px}
h1{font-size:20px;margin:0 0 4px}p{color:#aab;font-size:14px;line-height:1.5}label{display:block;margin:14px 0 6px;font-size:13px;color:#cde}
input{width:100%;padding:13px;border-radius:10px;border:1px solid #334;background:#0c1238;color:#fff;font-size:16px}
button{width:100%;margin-top:12px;padding:13px;border:0;border-radius:10px;background:#6a4cff;color:#fff;font-size:16px;font-weight:600}
button.g{background:#2b3470}.ok{color:#6f6}.bad{color:#f88}.box{background:#0c1238;border-radius:10px;padding:10px;margin-top:10px;font-size:14px;word-break:break-all}
</style></head><body><div class="card">
<h1>🔧 RG Ratul — সার্ভার সেটআপ</h1><p>শুধু অ্যাডমিনের জন্য। অ্যাডমিন পাসওয়ার্ড দিয়ে ঢুকে ডোমেন একবার সেট করলেই হবে; পরে যখন খুশি বদলানো যাবে।</p>
<div id="a"><label>অ্যাডমিন পাসওয়ার্ড</label><input id="pw" type="password" autocomplete="current-password">
<button id="go">প্রবেশ করুন</button></div>
<div id="b" style="display:none">
<div class="box">বর্তমান ডোমেন: <b id="cur">—</b><br>এই ঠিকানা দিয়ে খোলা হয়েছে: <b id="det">—</b></div>
<label>ডোমেন (যেমন server-738682.example.com)</label><input id="dm" placeholder="https://yourdomain.com" autocapitalize="off" autocorrect="off">
<button id="save">ডোমেন সেভ করুন</button>
<button class="g" id="auto">এই ঠিকানাটাই ব্যবহার করুন</button>
<button class="g" id="clr">মুছে অটো করুন</button>
<button class="g" id="out">বের হন</button></div>
<div id="m" class="box" style="display:none"></div></div>
<script>
var T="",$=function(i){return document.getElementById(i)};
function msg(t,ok){var m=$("m");m.style.display="block";m.className="box "+(ok?"ok":"bad");m.textContent=t}
function api(m,p,b){return fetch(p,{method:m,headers:Object.assign({"Content-Type":"application/json"},T?{Authorization:"Bearer "+T}:{}),body:b?JSON.stringify(b):undefined}).then(function(r){return r.json().catch(function(){return{ok:false,message:"সার্ভার সমস্যা"}})})}
function show(d){$("cur").textContent=d.domain||"(সেট করা নেই — অটো)";$("det").textContent=d.detected||"—";if(d.domain)$("dm").value=d.domain}
function load(){api("GET","/admin/domain").then(function(d){if(d.ok){show(d)}else{msg(d.message||"ব্যর্থ",0)}})}
$("go").onclick=function(){api("POST","/admin/login",{password:$("pw").value}).then(function(d){if(d.ok){T=d.token;$("pw").value="";$("a").style.display="none";$("b").style.display="block";$("m").style.display="none";load()}else msg(d.message||"পাসওয়ার্ড ভুল",0)})};
function set(b){api("POST","/admin/domain",b).then(function(d){if(d.ok){show(d);msg("✅ সেভ হয়েছে। অ্যাপ এখন ব্যবহার করবে: "+(d.active||"—"),1)}else msg(d.message||"ব্যর্থ",0)})}
$("save").onclick=function(){set({domain:$("dm").value})};
$("auto").onclick=function(){set({auto:true})};
$("clr").onclick=function(){$("dm").value="";set({domain:""})};
$("out").onclick=function(){api("POST","/admin/logout",{}).then(function(){T="";$("b").style.display="none";$("a").style.display="block";$("m").style.display="none"})};
$("pw").onkeydown=function(e){if(e.key==="Enter")$("go").click()};
</script></body></html>"""


# ------------------------------------------------------------------- handler
class H(BaseHTTPRequestHandler):
    server_version = "RGRatul/3"
    timeout = 60

    def log_message(self, *a):
        pass

    def ip(self):
        xf = self.headers.get("X-Forwarded-For")
        return xf.split(",")[0].strip() if xf else self.client_address[0]

    def detected_base(self):
        """রিকোয়েস্ট যে ডোমেন দিয়ে এসেছে (প্রক্সি/ডোমেন যাই হোক) — সেটা থেকে ঠিকানা চিনে নেয়।"""
        h = (self.headers.get("X-Forwarded-Host") or self.headers.get("Host") or "").split(",")[0].strip()
        proto = (self.headers.get("X-Forwarded-Proto") or "").split(",")[0].strip().lower()
        if not proto:
            proto = "http" if _is_private_host(h.rsplit(":", 1)[0].lower()) else "https"
        return normalize_domain(f"{proto}://{h}") or ""

    def server_address(self, c):
        """অ্যাপকে যে ঠিকানা জানানো হবে: অ্যাডমিনের সেট করা ডোমেন, না থাকলে অটো-চেনা ঠিকানা।"""
        return get_domain(c) or self.detected_base()

    def _send(self, code, data, ctype="application/json; charset=utf-8", extra=()):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "no-store")
        for k, v in extra:
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(data)

    def out(self, code, obj):
        self._send(code, json.dumps(obj, ensure_ascii=False).encode())

    def err(self, code, key, msg):
        self.out(code, {"ok": False, "error": key, "message": msg})

    def drain(self, limit=60 * 1024 * 1024):
        n = min(int(self.headers.get("Content-Length") or 0), limit)
        while n > 0:
            b = self.rfile.read(min(65536, n))
            if not b:
                break
            n -= len(b)

    def body(self, limit=MAX_BODY):
        n = int(self.headers.get("Content-Length") or 0)
        if n > limit:
            return None
        try:
            d = json.loads(self.rfile.read(n) or b"{}")
            return d if isinstance(d, dict) else None
        except Exception:
            return None

    # ---- authentication -------------------------------------------------
    def who(self, c):
        a = self.headers.get("Authorization", "")
        if not a.startswith("Bearer "):
            return None, None
        th = tok_hash(a[7:])
        r = c.execute("SELECT created FROM admin_sessions WHERE th=?", (th,)).fetchone()
        if r:
            if now() - r["created"] > ADMIN_TTL:
                c.execute("DELETE FROM admin_sessions WHERE th=?", (th,))
                return None, None
            return "admin", "admin"
        r = c.execute("SELECT phone FROM sessions WHERE th=?", (th,)).fetchone()
        if not r:
            return None, None
        u = c.execute("SELECT banned FROM users WHERE phone=?", (r["phone"],)).fetchone()
        if not u:
            return None, None
        if u["banned"]:
            return "banned", r["phone"]
        t = now()
        if t - _seen_w.get(r["phone"], 0) > 4:      # last_seen আপডেট (কম ঘনঘন) — অ্যাপ বন্ধ থাকলেও ফোনে ডাটা অন থাকলে সার্ভিস ছুঁয়ে অনলাইন রাখে
            _seen_w[r["phone"]] = t
            c.execute("UPDATE users SET last_seen=? WHERE phone=?", (t, r["phone"]))
        return "user", r["phone"]

    def version_ok(self, c):
        try:
            v = int(self.headers.get("X-App-Version", "0"))
        except ValueError:
            v = 0
        return v >= Si(c, "min_version")

    # ---- routing --------------------------------------------------------
    def do_GET(self):
        self.route("GET")

    def do_POST(self):
        self.route("POST")

    def route(self, method):
        u = urlparse(self.path)
        path = u.path
        q = {k: v[0] for k, v in parse_qs(u.query).items()}
        if method == "GET" and path in ("/setup", "/setup/"):
            return self._send(200, SETUP_HTML.encode("utf-8"), "text/html; charset=utf-8",
                              [("Content-Security-Policy", "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'; base-uri 'none'; form-action 'none'"),
                               ("X-Frame-Options", "DENY"), ("Referrer-Policy", "no-referrer")])
        if method == "GET" and path == "/address":          # অ্যাপের ADDRESS_URL হিসেবে ব্যবহার করা যায়: {"server": "https://..."}
            c = db()
            try:
                return self.out(200, {"server": self.server_address(c)})
            finally:
                c.close()
        if method == "GET" and path in ("/", "/health"):
            c = db()
            try:
                return self.out(200, {"ok": True, "service": "RG Ratul Server", "version": VERSION,
                                      "registration_open": S(c, "registration_open") == "1",
                                      "maintenance": S(c, "maintenance") == "1",
                                      "server": self.server_address(c)})
            finally:
                c.close()
        c = db()
        try:
            if method == "POST" and path == "/admin/login":
                return self.admin_login(c)
            role, me = self.who(c)
            if role is None:
                if method == "POST":
                    self.drain()
                return self.err(401, "auth", "Please log in again")
            if role == "banned":
                if method == "POST":
                    self.drain()
                return self.err(403, "banned", "Your account has been banned")
            if path.startswith("/admin/"):
                if role != "admin":
                    if method == "POST":
                        self.drain()
                    return self.err(403, "forbidden", "Not allowed")
                return self.admin_route(c, method, path, q)
            if role == "admin" and path not in ("/media",):
                return self.err(403, "forbidden", "This is for users only")
            if not self.version_ok(c) and role == "user":
                if method == "POST":
                    self.drain()
                return self.err(426, "update", "Please install the new version of the app")
            return self.user_route(c, role, me, method, path, q)
        except Exception as e:  # কখনও সার্ভার ক্র্যাশ নয়
            print("error:", method, path, repr(e))
            try:
                self.err(500, "server", "Server problem")
            except Exception:
                pass
        finally:
            c.close()

    # ================================================================ USER
    def user_route(self, c, role, me, method, path, q):
        if method == "GET":
            fn = {"/me": self.u_me, "/avatar": self.u_get_avatar,
                  "/media": self.u_get_media, "/contacts": self.u_contacts, "/lookup": self.u_lookup,
                  "/posts": self.u_posts, "/blocked": self.u_blocked, "/peek": self.u_peek,
                  "/call/pull": self.u_call_pull}.get(path)
            if not fn:
                return self.err(404, "nf", "Not found")
            return fn(c, role, me, q)
        if path == "/upload":
            return self.u_upload(c, me, q)
        if path == "/call/push":
            return self.u_call_push(c, me, q)
        d = self.body(MAX_AVATAR_BODY if path == "/avatar" else MAX_BODY)
        if d is None:
            return self.err(400, "bad", "Bad request")
        if path in ("/register", "/login"):
            return None
        fn = {"/sync": self.u_sync, "/ack": self.u_ack, "/read": self.u_read, "/send": self.u_send, "/call": self.u_call, "/profile": self.u_profile, "/avatar": self.u_set_avatar,
              "/delete_chat": self.u_delete_chat, "/delete_msg": self.u_delete_msg, "/typing": self.u_typing,
              "/contacts/add": self.u_contact_add, "/contacts/delete": self.u_contact_del, "/block": self.u_block,
              "/report": self.u_report, "/logout": self.u_logout, "/delete_account": self.u_delete_account}.get(path)
        if not fn:
            return self.err(404, "nf", "Not found")
        return fn(c, me, d)

    # register / login handled before auth
    def do_auth_post(self, path):
        d = self.body()
        if d is None:
            return self.err(400, "bad", "Bad request")
        c = db()
        try:
            if too_many("auth:" + self.ip(), 12):
                return self.err(429, "rate", "Too many attempts, try again in a minute")
            return self.register(c, d) if path == "/register" else self.login(c, d)
        finally:
            c.close()

    def register(self, c, d):
        if S(c, "registration_open") != "1":
            return self.err(403, "closed", "New accounts are closed right now")
        name = cut(str(d.get("name", "")).strip(), 40)
        phone = norm_phone(d.get("phone"))
        pw = str(d.get("password", ""))
        if not name:
            return self.err(400, "name", "Enter a name")
        if not phone:
            return self.err(400, "phone", "Enter the phone number with + and country code, e.g. +8801XXXXXXXXX")
        if len(pw) < 6 or len(pw) > 100:
            return self.err(400, "pw", "Password must be at least 6 characters")
        if c.execute("SELECT 1 FROM users WHERE phone=?", (phone,)).fetchone():
            return self.err(409, "exists", "An account already exists for this number, please log in")
        salt = secrets.token_hex(16)
        c.execute("INSERT INTO users(phone,name,salt,pw,created,last_seen) VALUES(?,?,?,?,?,?)",
                  (phone, name, salt, hash_pw(pw, salt), now(), now()))
        return self.out(200, {"ok": True, "token": new_session(c, phone), "phone": phone, "name": name,
                              "font": "default", "av": 0})

    def login(self, c, d):
        phone = norm_phone(d.get("phone"))
        pw = str(d.get("password", ""))[:100]
        if not phone:
            return self.err(400, "phone", "Enter the phone number with + and country code, e.g. +8801XXXXXXXXX")
        r = c.execute("SELECT * FROM users WHERE phone=?", (phone,)).fetchone()
        if not r:       # the number is not in the admin panel's user list
            return self.err(401, "nouser", "You are not registered. No account was found for this number — tap New account first.")
        if not hmac.compare_digest(hash_pw(pw, r["salt"]), r["pw"]):
            return self.err(401, "login", "Wrong password. Please try again.")
        if r["banned"]:
            return self.err(403, "banned", "Your account has been banned")
        return self.out(200, {"ok": True, "token": new_session(c, phone), "phone": phone, "name": r["name"],
                              "font": r["font"], "av": r["av"]})

    # ---- profile ---------------------------------------------------------
    def u_me(self, c, role, me, q):
        r = c.execute("SELECT * FROM users WHERE phone=?", (me,)).fetchone()
        return self.out(200, {"ok": True, "phone": me, "name": r["name"], "font": r["font"], "av": r["av"],
                              "about": r["about"], "verified": bool(r["verified"]),
                              "limits": {"image_mb": Si(c, "max_image_mb"), "video_mb": Si(c, "max_video_mb"), "file_mb": Si(c, "max_file_mb"),
                                         "media": S(c, "media_enabled") == "1"},
                              "maintenance": S(c, "maintenance") == "1", "notice": S(c, "notice")})

    def u_profile(self, c, me, d):
        sets, args = [], []
        if "name" in d:
            name = cut(str(d["name"]).strip(), 40)
            if not name:
                return self.err(400, "name", "Name cannot be empty")
            sets.append("name=?")
            args.append(name)
        if "font" in d:
            f = str(d["font"])
            if not re.fullmatch(r"[a-z0-9_]{1,20}", f):
                return self.err(400, "font", "Invalid font name")
            sets.append("font=?")
            args.append(f)
        if "about" in d:
            sets.append("about=?")
            args.append(cut(str(d["about"]).strip(), 120))
        if sets:
            c.execute(f"UPDATE users SET {', '.join(sets)} WHERE phone=?", (*args, me))
        r = c.execute("SELECT name,font,av,about FROM users WHERE phone=?", (me,)).fetchone()
        return self.out(200, {"ok": True, "name": r["name"], "font": r["font"], "av": r["av"], "about": r["about"]})

    def u_set_avatar(self, c, me, d):
        if too_many("av:" + me, 10):
            return self.err(429, "rate", "You are changing the photo too often, try again later")
        raw = str(d.get("image", ""))
        if not raw:
            c.execute("DELETE FROM avatars WHERE phone=?", (me,))
            c.execute("UPDATE users SET av=0 WHERE phone=?", (me,))
            return self.out(200, {"ok": True, "av": 0})
        try:
            img = base64.b64decode(raw, validate=True)
        except Exception:
            return self.err(400, "img", "Could not read the image")
        if len(img) > MAX_AVATAR:
            return self.err(400, "big", "Image too large (max 200 KB)")
        if not (img.startswith(b"\xff\xd8\xff") or img.startswith(b"\x89PNG\r\n\x1a\n")):
            return self.err(400, "img", "Only JPG or PNG images are allowed")
        ver = int(time.time() * 1000)
        c.execute("INSERT OR REPLACE INTO avatars(phone, img) VALUES(?,?)", (me, img))
        c.execute("UPDATE users SET av=? WHERE phone=?", (ver, me))
        return self.out(200, {"ok": True, "av": ver})

    def u_get_avatar(self, c, role, me, q):
        p = norm_phone(q.get("phone"))
        r = c.execute("SELECT img FROM avatars WHERE phone=?", (p,)).fetchone() if p else None
        if not r:
            return self.err(404, "nf", "No image")
        img = bytes(r["img"])
        self._send(200, img, "image/png" if img.startswith(b"\x89PNG") else "image/jpeg",
                   [("Cache-Control", "private, max-age=86400")])

    def u_logout(self, c, me, d):
        c.execute("DELETE FROM sessions WHERE th=?", (tok_hash(self.headers.get("Authorization", "")[7:]),))
        return self.out(200, {"ok": True})

    def u_delete_account(self, c, me, d):
        delete_user(c, me)
        threading.Thread(target=vacuum, daemon=True).start()
        return self.out(200, {"ok": True})

    # ---- contacts / lookup / block ----------------------------------------
    def u_lookup(self, c, role, me, q):
        p = norm_phone(q.get("phone"))
        if not p:
            return self.err(400, "phone", "Enter the number with + and country code, e.g. +8801XXXXXXXXX")
        if too_many("lk:" + me, 40):
            return self.err(429, "rate", "Please slow down")
        u = c.execute("SELECT * FROM users WHERE phone=? AND banned=0", (p,)).fetchone()
        if not u:
            return self.out(200, {"ok": True, "exists": False, "phone": p})
        return self.out(200, {"ok": True, "exists": True, "phone": p, **user_card(u)})

    def u_contacts(self, c, role, me, q):
        rows = c.execute("""SELECT c.phone, c.alias, u.name, u.font, u.av, u.verified, u.about FROM contacts c
                            LEFT JOIN users u ON u.phone=c.phone WHERE c.owner=? ORDER BY lower(CASE WHEN c.alias!=''
                            THEN c.alias ELSE u.name END)""", (me,)).fetchall()
        return self.out(200, {"ok": True, "contacts": [
            {"phone": r["phone"], "alias": r["alias"], "name": r["name"] or r["phone"], "font": r["font"] or "default",
             "av": r["av"] or 0, "verified": bool(r["verified"]), "about": r["about"] or ""} for r in rows]})

    def u_contact_add(self, c, me, d):
        if too_many("ca:" + me, 30):
            return self.err(429, "rate", "Adding too many numbers, please slow down")
        p = norm_phone(d.get("phone"))
        if not p:
            return self.err(400, "phone", "Enter the number with + and country code, e.g. +8801XXXXXXXXX")
        if p == me:
            return self.err(400, "self", "You cannot add your own number")
        u = c.execute("SELECT name FROM users WHERE phone=? AND banned=0", (p,)).fetchone()
        if not u:
            return self.err(404, "no_user", "This number is not on the app — ask them to install it and register")
        c.execute("INSERT OR REPLACE INTO contacts(owner,phone,alias,ts) VALUES(?,?,?,?)",
                  (me, p, cut(str(d.get("alias", "")).strip(), 40), now()))
        return self.out(200, {"ok": True, "phone": p, "name": u["name"]})

    def u_contact_del(self, c, me, d):
        c.execute("DELETE FROM contacts WHERE owner=? AND phone=?", (me, norm_phone(d.get("phone"))))
        return self.out(200, {"ok": True})

    def u_block(self, c, me, d):
        p = norm_phone(d.get("phone"))
        if not p or p == me:
            return self.err(400, "phone", "Enter a valid number")
        if d.get("on", True):
            c.execute("INSERT OR REPLACE INTO blocks VALUES(?,?,?)", (me, p, now()))
        else:
            c.execute("DELETE FROM blocks WHERE owner=? AND phone=?", (me, p))
        return self.out(200, {"ok": True})

    def u_blocked(self, c, role, me, q):
        rows = c.execute("""SELECT b.phone, u.name FROM blocks b LEFT JOIN users u ON u.phone=b.phone
                            WHERE b.owner=?""", (me,)).fetchall()
        return self.out(200, {"ok": True, "blocked": [{"phone": r["phone"], "name": r["name"] or r["phone"]} for r in rows]})

    # ---- chats / messages -------------------------------------------------






    def can_message(self, c, me, to):
        if S(c, "maintenance") == "1":
            return "Maintenance in progress, try again later"
        u = c.execute("SELECT banned FROM users WHERE phone=?", (to,)).fetchone()
        if not u or u["banned"]:
            return "NOUSER"
        if c.execute("SELECT 1 FROM blocks WHERE owner=? AND phone=?", (to, me)).fetchone():
            return "Messages cannot be sent to this number"
        return None

    def u_send(self, c, me, d):
        """মেসেজ ডাটাবেসে জমা হয় না — শুধু প্রাপকের কিউ-তে যায়; প্রাপক পেলেই মুছে যায়।"""
        if too_many("send:" + me, 40):
            return self.err(429, "rate", "Sending too fast, please slow down")
        to = norm_phone(d.get("to"))
        text = str(d.get("text", "")).strip()
        mk = str(d.get("kind") or "text")
        if mk not in ("text", "nudge", "location"):
            mk = "text"
        if mk == "nudge":
            text = text or "like"
        if mk == "location" and not re.fullmatch(r"-?\d{1,3}(\.\d+)?,-?\d{1,3}(\.\d+)?", text):
            return self.err(400, "loc", "Invalid location")
        uid = str(d.get("uid") or "")
        if not re.fullmatch(r"[0-9a-f]{8,32}", uid):
            uid = secrets.token_hex(8)
        if not to:
            return self.err(400, "phone", "Enter the number with + and country code, e.g. +8801XXXXXXXXX")
        if to == me:
            return self.err(400, "self", "You cannot send to your own number")
        if not text:
            return self.err(400, "empty", "Message is empty")
        if len(text) > MAX_TEXT:
            return self.err(400, "long", f"Message can be at most {MAX_TEXT} characters")
        bad = self.can_message(c, me, to)
        if bad == "NOUSER":
            return self.err(404, "no_user", "This number is not on the app — ask them to install it and register")
        if bad:
            return self.err(403, "blocked", bad)
        if not c.execute("SELECT 1 FROM mlog WHERE sender=? AND uid=?", (me, uid)).fetchone():   # পুনরায় চেষ্টায় ডুপ্লিকেট নয়
            enqueue(c, to, me, "msg", {"text": text, "mk": mk, "media": None}, uid)
            log_msg(c, uid, me, to, mk, text)
        _typing.pop((me, to), None)
        return self.out(200, {"ok": True, "uid": uid, "ts": now()})

    def u_call(self, c, me, d):
        """কল সিগন্যাল (ring/accept/reject/end)। সার্ভারে কিছুই জমা থাকে না: ঘটনা শুধু প্রাপকের কিউ-তে যায়,
        ফোন পেয়ে ack দিলেই মুছে যায়; কল শেষ হলে ওই কলের বাকি সব ঘটনাও সঙ্গে সঙ্গে মোছা হয়। কোনো লগ/মেসেজ লেখা হয় না।"""
        if too_many("call:" + me, 60):
            return self.err(429, "rate", "Too many call requests, please slow down")
        to = norm_phone(d.get("to"))
        act = str(d.get("act") or "")
        cid = str(d.get("cid") or "")
        mode = "video" if d.get("mode") == "video" else "voice"
        if act not in ("ring", "accept", "reject", "end") or not re.fullmatch(r"[0-9a-f]{8,32}", cid):
            return self.err(400, "bad", "Bad request")
        if not to or to == me:
            return self.err(400, "phone", "Enter a valid number")
        data = {"cid": cid, "act": act, "mode": mode}
        if act == "ring":
            bad = self.can_message(c, me, to)
            if bad == "NOUSER":
                return self.err(404, "no_user", "This number is not on the app")
            if bad:
                return self.err(403, "blocked", bad)
            u = c.execute("SELECT name FROM users WHERE phone=?", (me,)).fetchone()
            data["name"] = cut(u["name"] if u else me, 60)
        else:
            try:
                data["secs"] = max(0, min(int(d.get("secs") or 0), 86400))
            except (TypeError, ValueError):
                data["secs"] = 0
            # এই কলের পুরনো বাকি ঘটনা (যেমন না-ধরা ring) সরিয়ে দিই — সার্ভারে আবর্জনা থাকে না
            if act in ("reject", "end"):
                queue_delete(c, "to_phone=? AND frm=? AND kind='call' AND uid=?", (to, me, cid))
                relay_drop(cid)          # কল শেষ — এই কলের পুরো লাইভ বাফার সঙ্গে সঙ্গে খালি
        enqueue(c, to, me, "call", data, cid)
        return self.out(200, {"ok": True, "cid": cid, "ts": now()})

    def u_call_push(self, c, me, q):
        """কাঁচা বাইট টুকরো (অডিও/ভিডিও) প্রাপকের RAM-কিউতে রাখে।"""
        n = int(self.headers.get("Content-Length") or 0)
        cid, ch = str(q.get("cid") or ""), ("v" if q.get("ch") == "v" else "a")
        to = norm_phone(q.get("to"))
        limit = MAX_V_CHUNK if ch == "v" else MAX_A_CHUNK
        if n <= 0 or n > limit or not re.fullmatch(r"[0-9a-f]{8,32}", cid) or not to or to == me:
            self.drain()
            return self.err(400, "bad", "Bad request")
        data = self.rfile.read(n)
        with _relay_cv:
            r = _relay.get(cid)
            if r is None:
                if len(_relay) > 400 or relay_bytes() + n > RELAY_MAX_BYTES:
                    return self.err(503, "busy", "Server busy")
                if self.can_message(c, me, to):          # ব্লক/নিষিদ্ধ হলে কল-ডাটা নয়
                    return self.err(403, "blocked", "Not allowed")
                r = _relay[cid] = {"a": me, "b": to, "ts": time.time(), "seq": 0, "q": {}}
            if me not in (r["a"], r["b"]) or to not in (r["a"], r["b"]) or to == me:
                return self.err(403, "forbidden", "Not allowed")
            if relay_bytes() + n > RELAY_MAX_BYTES:
                return self.err(503, "busy", "Server busy")
            r["seq"] += 1
            r["ts"] = time.time()
            lst = r["q"].setdefault(to, [])
            if ch == "v":
                lst[:] = [x for x in lst if x[2] != "v"]          # ভিডিও: শুধু সর্বশেষ ফ্রেম
            lst.append((r["seq"], time.time(), ch, data))
            while sum(1 for x in lst if x[2] == "a") > 150:        # অডিও ২০-৩০ সেকেন্ডের বেশি জমতে দিই না
                for i, x in enumerate(lst):
                    if x[2] == "a":
                        del lst[i]
                        break
            _relay_cv.notify_all()
        return self.out(200, {"ok": True})

    def u_call_pull(self, c, role, me, q):
        """আমার জন্য আসা টুকরো দেয় (সর্বোচ্চ ~১.৫ সেকেন্ড অপেক্ষা করে — লং-পোল, তাই দেরি কম)। যা দেওয়া হলো তা মুছে যায়।"""
        cid = str(q.get("cid") or "")
        ch = q.get("ch")        # "a" / "v" / খালি = দুটোই
        try:
            wait = max(0.0, min(float(q.get("wait") or 0), 2.0))
        except (TypeError, ValueError):
            wait = 0.0
        if not re.fullmatch(r"[0-9a-f]{8,32}", cid):
            return self.err(400, "bad", "Bad request")
        end = time.time() + wait
        out = []
        with _relay_cv:
            while True:
                r = _relay.get(cid)
                if r is not None and me in (r["a"], r["b"]):
                    lst = r["q"].get(me, [])
                    take = [x for x in lst if ch not in ("a", "v") or x[2] == ch]
                    if take:
                        r["q"][me] = [x for x in lst if x not in take]
                        out = take
                        break
                left = end - time.time()
                if left <= 0:
                    break
                _relay_cv.wait(left)
            live = r is not None
        return self.out(200, {"ok": True, "live": live, "chunks": [
            {"s": x[0], "c": x[2], "d": base64.b64encode(x[3]).decode()} for x in out]})

    def u_typing(self, c, me, d):
        to = norm_phone(d.get("to"))
        if to and not too_many("ty:" + me, 60):
            _typing[(me, to)] = time.time()
            if len(_typing) > 5000:
                _typing.clear()
        return self.out(200, {"ok": True})

    def u_delete_chat(self, c, me, d):
        """দুজনের ফোন থেকেই চ্যাট মোছার নির্দেশ; কিউ-তে আটকে থাকা আইটেমও সরে যায়।"""
        other = norm_phone(d.get("with"))
        if not other:
            return self.err(400, "phone", "Enter a valid number")
        queue_delete(c, "(to_phone=? AND frm=?) OR (to_phone=? AND frm=?)", (me, other, other, me))
        enqueue(c, other, me, "delchat", {})
        c.execute("UPDATE mlog SET deleted=1 WHERE (sender=? AND receiver=?) OR (sender=? AND receiver=?)", (me, other, other, me))
        return self.out(200, {"ok": True})

    def u_delete_msg(self, c, me, d):
        """নিজের পাঠানো মেসেজ সবার কাছ থেকে মোছা।"""
        to = norm_phone(d.get("to"))
        uid = str(d.get("uid") or "")
        if not to or not re.fullmatch(r"[0-9a-f]{8,32}", uid):
            return self.err(400, "bad", "Bad request")
        queue_delete(c, "to_phone=? AND frm=? AND uid=? AND kind='msg'", (to, me, uid))
        enqueue(c, to, me, "del", {}, uid)
        c.execute("UPDATE mlog SET deleted=1 WHERE sender=? AND uid=?", (me, uid))
        return self.out(200, {"ok": True})

    def u_read(self, c, me, d):
        """পড়া হয়েছে — প্রেরকের অ্যাপে ✓✓ দেখাতে।"""
        frm = norm_phone(d.get("from"))
        uids = [str(u) for u in (d.get("uids") or [])[:100] if re.fullmatch(r"[0-9a-f]{8,32}", str(u))]
        if frm and uids and not too_many("rd:" + me, 150):
            enqueue(c, frm, me, "read", {"uids": uids})
        return self.out(200, {"ok": True})

    def u_ack(self, c, me, d):
        """নোটিফিকেশন সার্ভিস: ফোনে জমা হওয়া টেক্সট মেসেজ সার্ভার থেকে মুছে দেয় (প্রেরকের ✓✓ হয়)।"""
        ack_queue(c, me, d.get("ids") or [])
        return self.out(200, {"ok": True})

    def u_peek(self, c, role, me, q):
        """অ্যাপ বন্ধ থাকলে নোটিফিকেশনের জন্য শুধু দেখে — অনলাইন চিহ্ন বদলায় না, কিছু মোছে না।"""
        try:
            after = int(q.get("after") or 0)
        except (TypeError, ValueError):
            after = 0
        items = []
        for r in c.execute("SELECT id,kind,frm,uid,data,ts FROM queue WHERE to_phone=? AND id>? AND kind='msg' "
                           "ORDER BY id LIMIT 50", (me, after)):
            try:
                data = json.loads(r["data"])
            except ValueError:
                data = {}
            items.append({"id": r["id"], "from": r["frm"], "uid": r["uid"], "ts": r["ts"], "text": data.get("text", ""),
                          "mk": data.get("mk", "text"), "media": data.get("media")})
        calls = []          # অ্যাপ বন্ধ থাকলে ফোনে রিং বাজানোর জন্য: শুধু চলতি (না-ধরা, ৫০ সেকেন্ডের মধ্যে) ring; কিছু মোছে না
        for r in c.execute("SELECT frm,uid,data,ts FROM queue WHERE to_phone=? AND kind='call' AND ts>? ORDER BY id LIMIT 5",
                           (me, now() - 50)):
            try:
                cd = json.loads(r["data"])
            except ValueError:
                continue
            if cd.get("act") == "ring":
                calls.append({"from": r["frm"], "cid": r["uid"], "ts": r["ts"], "name": cd.get("name", r["frm"]),
                              "mode": cd.get("mode", "voice")})
        names = {}
        for it in items + calls:
            if it["from"] not in names:
                u = c.execute("SELECT name FROM users WHERE phone=?", (it["from"],)).fetchone()
                names[it["from"]] = u["name"] if u else it["from"]
        return self.out(200, {"ok": True, "items": items, "calls": calls, "names": names})

    def u_sync(self, c, me, d):
        """অ্যাপ প্রতি ০.৩ সেকেন্ডে ডাকে। ack দেওয়া আইটেম সার্ভার থেকে মুছে যায়।"""
        ack_queue(c, me, d.get("ack") or [])
        try:
            after = int(d.get("after") or 0)
        except (TypeError, ValueError):
            after = 0
        events = []
        for r in c.execute("SELECT id,kind,frm,uid,data,ts FROM queue WHERE to_phone=? AND id>? ORDER BY id LIMIT 100",
                           (me, after)):
            try:
                data = json.loads(r["data"])
            except ValueError:
                data = {}
            ev = {"id": r["id"], "kind": r["kind"], "from": r["frm"], "uid": r["uid"], "ts": r["ts"]}
            ev.update(data)
            events.append(ev)
        watch = []
        for p in (d.get("watch") or [])[:200]:
            p = norm_phone(p)
            if p and p != me and p not in watch:
                watch.append(p)
        onl, typing, profiles, ago = [], [], {}, {}
        sig = ""
        if watch:
            marks = ",".join("?" * len(watch))
            blockers = {r["owner"] for r in c.execute(
                f"SELECT owner FROM blocks WHERE phone=? AND owner IN ({marks})", (me, *watch))}
            rows = c.execute(f"SELECT phone,name,font,av,verified,about,last_seen FROM users WHERE banned=0 "
                             f"AND phone IN ({marks})", watch).fetchall()
            for u in rows:
                profiles[u["phone"]] = {"name": u["name"], "font": u["font"], "av": u["av"],
                                        "verified": bool(u["verified"]), "about": u["about"]}
                if u["phone"] not in blockers:
                    if online(u):
                        onl.append(u["phone"])
                    elif u["last_seen"] > 0 and now() - u["last_seen"] < LAST_SEEN_MAX:
                        ago[u["phone"]] = max(0, now() - u["last_seen"])      # "Was online N minutes ago" এর জন্য
                if _typing.get((u["phone"], me), 0) > time.time() - 5:
                    typing.append(u["phone"])
            sig = hashlib.md5(json.dumps(profiles, sort_keys=True, ensure_ascii=False).encode()).hexdigest()[:10]
        out = {"ok": True, "events": events, "online": onl, "ago": ago, "typing": typing, "pver": sig}
        if watch and d.get("pver") != sig:
            out["profiles"] = profiles
        pr = c.execute("SELECT COUNT(*) n, COALESCE(MAX(id),0) m, COALESCE(SUM(pinned),0) p FROM posts").fetchone()
        ptver = f"{pr['n']}:{pr['m']}:{pr['p']}"
        out["ptver"] = ptver
        if d.get("ptver") != ptver:
            out.update(posts=self.post_items(c), latest=pr["m"])
        u = c.execute("SELECT name,font,av,about,verified FROM users WHERE phone=?", (me,)).fetchone()
        cfg = {"name": u["name"], "font": u["font"], "av": u["av"], "about": u["about"], "verified": bool(u["verified"]),
               "limits": {"image_mb": Si(c, "max_image_mb"), "video_mb": Si(c, "max_video_mb"), "file_mb": Si(c, "max_file_mb"),
                          "media": S(c, "media_enabled") == "1"},
               "maintenance": S(c, "maintenance") == "1", "notice": S(c, "notice")}
        cver = hashlib.md5(json.dumps(cfg, sort_keys=True, ensure_ascii=False).encode()).hexdigest()[:10]
        out["cver"] = cver
        if d.get("cver") != cver:
            out["cfg"] = cfg
        return self.out(200, out)

    # ---- media ------------------------------------------------------------
    def read_upload(self, c, kind, owner, limit_mb):
        """বডি ডিস্কে স্ট্রিম করে লেখে; (id, size, thumbBytes) বা এরর ফেরত দেয়।"""
        n = int(self.headers.get("Content-Length") or 0)
        if n <= 0:
            self.err(400, "empty", "File is empty")
            return None
        if n > limit_mb * 1024 * 1024:
            self.drain()
            self.err(413, "big", f"File too large (max {limit_mb} MB)")
            return None
        if shutil.disk_usage(MEDIA_DIR).free < MIN_FREE_BYTES + n:
            self.drain()
            self.err(507, "disk", "Server is out of space")
            return None
        quota = Si(c, "user_quota_mb") * 1024 * 1024
        if owner != "admin" and quota:
            used = c.execute("SELECT COALESCE(SUM(size),0) s FROM media WHERE owner=?", (owner,)).fetchone()["s"]
            if used + n > quota:
                self.drain()
                self.err(403, "quota", "Your upload limit is full, delete old media")
                return None
        tmp = os.path.join(MEDIA_DIR, "tmp_" + secrets.token_hex(8))
        got, head = 0, b""
        try:
            with open(tmp, "wb") as fh:
                while got < n:
                    b = self.rfile.read(min(65536, n - got))
                    if not b:
                        break
                    if len(head) < 16:
                        head += b[:16]
                    fh.write(b)
                    got += len(b)
            if got != n:
                raise ValueError("incomplete")
            ok, mime, ext = sniff(kind, head, self.headers.get("X-File-Name"))
            if not ok:
                self.err(400, "type", "Invalid file type")
                os.remove(tmp)
                return None
            fname = secrets.token_hex(12) + "." + ext
            os.replace(tmp, os.path.join(MEDIA_DIR, fname))
        except Exception:
            try:
                os.remove(tmp)
            except OSError:
                pass
            self.err(400, "upload", "Upload did not complete")
            return None
        thumb = None
        t = self.headers.get("X-Thumb")
        if t and kind == "image" and len(t) < 60000:
            try:
                tb = base64.b64decode(t, validate=True)
                if tb.startswith(b"\xff\xd8\xff") and len(tb) <= 45000:
                    thumb = tb
            except Exception:
                pass
        nm = safe_name(self.headers.get("X-File-Name"))
        cur = c.execute("INSERT INTO media(owner,kind,mime,size,name,path,thumb,ts) VALUES(?,?,?,?,?,?,?,?)",
                        (owner, kind, mime, n, nm, fname, thumb, now()))
        return cur.lastrowid, n, nm, mime

    def u_upload(self, c, me, q):
        kind = q.get("kind")
        to = norm_phone(q.get("to"))
        if kind not in ("image", "video", "file") or not to or to == me:
            self.drain()
            return self.err(400, "bad", "Bad request")
        if S(c, "media_enabled") != "1":
            self.drain()
            return self.err(403, "off", "Sending photos/videos/files is turned off right now")
        if too_many("up:" + me, 12):
            self.drain()
            return self.err(429, "rate", "Uploading too fast, please slow down")
        bad = self.can_message(c, me, to)
        if bad:
            self.drain()
            if bad == "NOUSER":
                return self.err(404, "no_user", "This number is not on the app")
            return self.err(403, "blocked", bad)
        res = self.read_upload(c, kind, me, Si(c, {"image": "max_image_mb", "video": "max_video_mb", "file": "max_file_mb"}[kind]))
        if not res:
            return None
        mid, size, name, mime = res
        uid = str(q.get("uid") or "")
        if not re.fullmatch(r"[0-9a-f]{8,32}", uid):
            uid = secrets.token_hex(8)
        cap = cut(unquote(q.get("caption", "")), 500)
        meta = {"id": mid, "size": size, "name": name, "mime": mime}
        enqueue(c, to, me, "msg", {"text": cap, "mk": kind, "media": meta}, uid, mid)
        log_msg(c, uid, me, to, kind, cap, name)   # ফাইল ডিস্কে: প্রাপক নামালেই মুছবে
        _typing.pop((me, to), None)
        return self.out(200, {"ok": True, "uid": uid, "ts": now(), "media": meta})

    def media_allowed(self, c, role, me, mid):
        if c.execute("SELECT 1 FROM posts WHERE media_id=?", (mid,)).fetchone():
            return True
        if role == "admin":
            return bool(c.execute("SELECT 1 FROM reports WHERE media_id=?", (mid,)).fetchone() or
                        c.execute("SELECT 1 FROM media WHERE id=? AND owner='admin'", (mid,)).fetchone())
        return bool(c.execute("SELECT 1 FROM queue WHERE media_id=? AND to_phone=?", (mid, me)).fetchone())

    def u_get_media(self, c, role, me, q):
        try:
            mid = int(q.get("id"))
        except (TypeError, ValueError):
            return self.err(400, "bad", "Bad request")
        if not self.media_allowed(c, role, me, mid):
            return self.err(404, "nf", "File not found")
        r = c.execute("SELECT * FROM media WHERE id=?", (mid,)).fetchone()
        if not r:
            return self.err(404, "nf", "File not found")
        if q.get("thumb") == "1":
            if not r["thumb"]:
                return self.err(404, "nf", "No thumbnail")
            return self._send(200, bytes(r["thumb"]), "image/jpeg", [("Cache-Control", "private, max-age=604800")])
        path = os.path.join(MEDIA_DIR, os.path.basename(r["path"]))
        if not os.path.exists(path):
            return self.err(404, "nf", "File was deleted")
        size = os.path.getsize(path)
        start, end, code = 0, size - 1, 200
        rg = self.headers.get("Range", "")
        m = re.fullmatch(r"bytes=(\d*)-(\d*)", rg)
        if m and (m.group(1) or m.group(2)):
            if m.group(1):
                start = int(m.group(1))
                end = int(m.group(2)) if m.group(2) else size - 1
            else:
                start = max(0, size - int(m.group(2)))
            end = min(end, size - 1)
            if start > end:
                return self.err(416, "range", "Bad range")
            code = 206
        self.send_response(code)
        self.send_header("Content-Type", r["mime"])
        self.send_header("Content-Length", str(end - start + 1))
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Content-Disposition", "attachment")
        self.send_header("Cache-Control", "private, max-age=86400")
        if code == 206:
            self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
        self.end_headers()
        with open(path, "rb") as fh:
            fh.seek(start)
            left = end - start + 1
            while left > 0:
                b = fh.read(min(65536, left))
                if not b:
                    break
                self.wfile.write(b)
                left -= len(b)

    # ---- posts (কোর্স/নোটিশ) ----------------------------------------------
    def post_items(self, c):
        rows = c.execute("""SELECT p.*, d.size, d.name, d.mime, d.kind AS mkind, (d.thumb IS NOT NULL) AS has_thumb
                            FROM posts p LEFT JOIN media d ON d.id=p.media_id
                            ORDER BY p.pinned DESC, p.id DESC LIMIT 100""").fetchall()
        return [{"id": r["id"], "kind": r["kind"], "title": r["title"], "body": r["body"], "pinned": bool(r["pinned"]),
                 "ts": r["ts"], "media": ({"id": r["media_id"], "size": r["size"], "name": r["name"],
                                           "mime": r["mime"], "kind": r["mkind"], "thumb": bool(r["has_thumb"])}
                                          if r["media_id"] and r["size"] is not None else None)} for r in rows]

    def u_posts(self, c, role, me, q):
        r = c.execute("SELECT COUNT(*) n, COALESCE(MAX(id),0) m, COALESCE(SUM(pinned),0) p FROM posts").fetchone()
        ver = f"{r['n']}:{r['m']}:{r['p']}"
        if q.get("ver") == ver:
            return self.out(200, {"ok": True, "same": True})
        return self.out(200, {"ok": True, "ver": ver, "latest": r["m"], "posts": self.post_items(c)})

    # ---- reports ----------------------------------------------------------
    def u_report(self, c, me, d):
        """সার্ভারে মেসেজ থাকে না, তাই অ্যাপ রিপোর্টের সাথে মেসেজের লেখা পাঠায়।"""
        if too_many("rp:" + me, 10):
            return self.err(429, "rate", "Please slow down")
        target = norm_phone(d.get("phone"))
        if not target:
            return self.err(400, "phone", "Enter a valid number")
        reason = str(d.get("reason", "")).strip()[:300]
        uid = str(d.get("uid") or "")
        uid = uid if re.fullmatch(r"[0-9a-f]{8,32}", uid) else ""
        snap = {"text": cut(str(d.get("text", "")), MAX_TEXT), "kind": str(d.get("kind", "text"))[:10]}
        c.execute("INSERT INTO reports(reporter,target,message_id,media_id,reason,snapshot,ts,uid) VALUES(?,?,?,?,?,?,?,?)",
                  (me, target, 0, 0, reason, json.dumps(snap, ensure_ascii=False), now(), uid))
        return self.out(200, {"ok": True})

    def admin_login(self, c):
        d = self.body()
        if d is None:
            return self.err(400, "bad", "Bad request")
        ip = self.ip()
        t = time.time()
        with _lock:
            f = _fails.get(ip, {"n": 0, "until": 0})
            if f["until"] > t:
                wait = int(f["until"] - t)
                return self.err(429, "locked", f"Too many wrong attempts; try again in {wait // 60 + 1} min")
        pw = str(d.get("password", ""))[:200]
        if too_many("adm:" + ip, 8, 600) or not admin_ok(pw):
            with _lock:
                f = _fails.get(ip, {"n": 0, "until": 0})
                f["n"] += 1
                if f["n"] >= 5:
                    f["until"] = t + 900
                    f["n"] = 0
                _fails[ip] = f
            log(c, "Admin login failed", "", ip)
            time.sleep(0.8)
            return self.err(401, "login", "Wrong admin password")
        with _lock:
            _fails.pop(ip, None)
        tok = secrets.token_hex(32)
        c.execute("INSERT INTO admin_sessions VALUES(?,?,?)", (tok_hash(tok), now(), ip))
        c.execute("DELETE FROM admin_sessions WHERE created < ?", (now() - ADMIN_TTL,))
        log(c, "Admin login", "", ip)
        return self.out(200, {"ok": True, "token": tok, "ttl": ADMIN_TTL})

    def admin_route(self, c, method, path, q):
        ip = self.ip()
        if method == "GET":
            fn = {"/admin/stats": self.a_stats, "/admin/users": self.a_users, "/admin/posts": self.a_posts,
                  "/admin/media": self.a_media, "/admin/reports": self.a_reports, "/admin/settings": self.a_settings_get,
                  "/admin/audit": self.a_audit, "/admin/chats": self.a_chats, "/admin/chat": self.a_chat,
                  "/admin/domain": self.a_domain_get}.get(path)
            if not fn:
                return self.err(404, "nf", "Not found")
            return fn(c, q)
        if path == "/admin/upload":
            return self.a_upload(c, q, ip)
        d = self.body(MAX_BODY)
        if d is None:
            return self.err(400, "bad", "Bad request")
        fn = {"/admin/user": self.a_user_action, "/admin/post": self.a_post_new, "/admin/post_delete": self.a_post_del,
              "/admin/post_pin": self.a_post_pin, "/admin/media_delete": self.a_media_del,
              "/admin/report": self.a_report_action, "/admin/settings": self.a_settings_set,
              "/admin/cleanup": self.a_cleanup, "/admin/wipe": self.a_wipe, "/admin/vacuum": self.a_vacuum, "/admin/msg_edit": self.a_msg_edit, "/admin/msg_delete": self.a_msg_delete, "/admin/logout": self.a_logout, "/admin/password": self.a_password,
              "/admin/domain": self.a_domain_set}.get(path)
        if not fn:
            return self.err(404, "nf", "Not found")
        return fn(c, d, ip)

    def a_stats(self, c, q):
        one = lambda sql, *a: c.execute(sql, a).fetchone()[0]
        ms = one("SELECT COALESCE(SUM(size),0) FROM media")
        try:
            dbsize = os.path.getsize(DB_PATH)
        except OSError:
            dbsize = 0
        free = shutil.disk_usage(MEDIA_DIR).free
        return self.out(200, {"ok": True, "users": one("SELECT COUNT(*) FROM users"),
                              "online": one("SELECT COUNT(*) FROM users WHERE last_seen>?", now() - 30),
                              "new_today": one("SELECT COUNT(*) FROM users WHERE created>?", now() - 86400),
                              "banned": one("SELECT COUNT(*) FROM users WHERE banned=1"),
                              "messages": one("SELECT COUNT(*) FROM queue WHERE kind='msg'"),
                              "messages_today": one("SELECT COUNT(*) FROM queue WHERE kind='msg' AND ts>?", now() - 86400),
                              "queue": one("SELECT COUNT(*) FROM queue"),
                              "images": one("SELECT COUNT(*) FROM media WHERE kind='image'"),
                              "videos": one("SELECT COUNT(*) FROM media WHERE kind='video'"),
                              "media_mb": round(ms / 1048576, 1), "db_kb": round(dbsize / 1024),
                              "posts": one("SELECT COUNT(*) FROM posts"),
                              "reports": one("SELECT COUNT(*) FROM reports WHERE status='open'"),
                              "free_gb": round(free / 1073741824, 1),
                              "log_msgs": one("SELECT COUNT(*) FROM mlog")})

    def a_users(self, c, q):
        s = "%" + str(q.get("q", "")).strip().replace("%", "") + "%"
        off = max(0, int(q.get("offset", "0") or 0))
        rows = c.execute("""SELECT u.*, (SELECT COUNT(*) FROM queue q WHERE q.frm=u.phone AND q.kind='msg') AS msgs,
                            (SELECT COALESCE(SUM(size),0) FROM media d WHERE d.owner=u.phone) AS mbytes
                            FROM users u WHERE u.phone LIKE ? OR u.name LIKE ? ORDER BY u.created DESC LIMIT 40 OFFSET ?""",
                         (s, s, off)).fetchall()
        return self.out(200, {"ok": True, "users": [
            {"phone": r["phone"], "name": r["name"], "created": r["created"], "last_seen": r["last_seen"],
             "banned": bool(r["banned"]), "verified": bool(r["verified"]), "av": r["av"], "font": r["font"],
             "msgs": r["msgs"], "media_mb": round(r["mbytes"] / 1048576, 1)} for r in rows]})

    def a_user_action(self, c, d, ip):
        p = norm_phone(d.get("phone"))
        act = str(d.get("action", ""))
        if not p or not c.execute("SELECT 1 FROM users WHERE phone=?", (p,)).fetchone():
            return self.err(404, "nf", "User not found")
        if act == "ban":
            c.execute("UPDATE users SET banned=1 WHERE phone=?", (p,))
            c.execute("DELETE FROM sessions WHERE phone=?", (p,))
        elif act == "unban":
            c.execute("UPDATE users SET banned=0 WHERE phone=?", (p,))
        elif act in ("verify", "unverify"):
            c.execute("UPDATE users SET verified=? WHERE phone=?", (1 if act == "verify" else 0, p))
        elif act == "logout":
            c.execute("DELETE FROM sessions WHERE phone=?", (p,))
        elif act == "remove_avatar":
            c.execute("DELETE FROM avatars WHERE phone=?", (p,))
            c.execute("UPDATE users SET av=0 WHERE phone=?", (p,))
        elif act == "rename":
            n = str(d.get("value", "")).strip()[:40]
            if not n:
                return self.err(400, "name", "Enter a name")
            c.execute("UPDATE users SET name=? WHERE phone=?", (n, p))
        elif act == "reset_pw":
            pw = str(d.get("value", ""))
            if len(pw) < 6 or len(pw) > 100:
                return self.err(400, "pw", "New password must be at least 6 characters")
            salt = secrets.token_hex(16)
            c.execute("UPDATE users SET salt=?, pw=? WHERE phone=?", (salt, hash_pw(pw, salt), p))
            c.execute("DELETE FROM sessions WHERE phone=?", (p,))
        elif act == "delete":
            delete_user(c, p)
            threading.Thread(target=vacuum, daemon=True).start()
        else:
            return self.err(400, "bad", "Unknown action")
        log(c, "User: " + act, p, ip)
        return self.out(200, {"ok": True})

    def a_posts(self, c, q):
        return self.out(200, {"ok": True, "posts": self.post_items(c)})

    def a_upload(self, c, q, ip):
        kind = q.get("kind")
        if kind not in ("image", "video"):
            self.drain()
            return self.err(400, "bad", "Bad request")
        res = self.read_upload(c, kind, "admin", max(Si(c, "max_video_mb"), 100) if kind == "video" else 20)
        if not res:
            return None
        log(c, "Admin upload", f"{kind} {res[1]} bytes", ip)
        return self.out(200, {"ok": True, "media_id": res[0], "size": res[1]})

    def a_post_new(self, c, d, ip):
        title = cut(str(d.get("title", "")).strip(), 120)
        if not title:
            return self.err(400, "title", "Enter a title")
        kind = d.get("kind") if d.get("kind") in ("course", "notice") else "course"
        mid = 0
        if d.get("media_id"):
            try:
                mid = int(d["media_id"])
            except (TypeError, ValueError):
                return self.err(400, "bad", "Bad request")
            if not c.execute("SELECT 1 FROM media WHERE id=? AND owner='admin'", (mid,)).fetchone():
                return self.err(404, "nf", "Media not found")
        cur = c.execute("INSERT INTO posts(kind,title,body,media_id,pinned,ts) VALUES(?,?,?,?,?,?)",
                        (kind, title, cut(str(d.get("body", "")).strip(), 4000), mid, 1 if d.get("pinned") else 0, now()))
        log(c, "Post created", title, ip)
        return self.out(200, {"ok": True, "id": cur.lastrowid})

    def a_post_del(self, c, d, ip):
        try:
            pid = int(d.get("id"))
        except (TypeError, ValueError):
            return self.err(400, "bad", "Bad request")
        r = c.execute("SELECT title, media_id FROM posts WHERE id=?", (pid,)).fetchone()
        if not r:
            return self.err(404, "nf", "Post not found")
        c.execute("DELETE FROM posts WHERE id=?", (pid,))
        if r["media_id"]:
            del_media(c, [r["media_id"]])
        log(c, "Post deleted", r["title"], ip)
        threading.Thread(target=vacuum, daemon=True).start()
        return self.out(200, {"ok": True})

    def a_post_pin(self, c, d, ip):
        try:
            pid = int(d.get("id"))
        except (TypeError, ValueError):
            return self.err(400, "bad", "Bad request")
        c.execute("UPDATE posts SET pinned=? WHERE id=?", (1 if d.get("pinned") else 0, pid))
        log(c, "Post pinned", pid, ip)
        return self.out(200, {"ok": True})

    def a_media(self, c, q):
        order = "size DESC" if q.get("sort") == "size" else "id DESC"
        off = max(0, int(q.get("offset", "0") or 0))
        rows = c.execute(f"SELECT id,owner,kind,size,name,ts FROM media ORDER BY {order} LIMIT 40 OFFSET ?", (off,)).fetchall()
        return self.out(200, {"ok": True, "media": [dict(r) for r in rows]})

    def a_media_del(self, c, d, ip):
        try:
            mid = int(d.get("id"))
        except (TypeError, ValueError):
            return self.err(400, "bad", "Bad request")
        c.execute("DELETE FROM messages WHERE media_id=?", (mid,))
        c.execute("DELETE FROM queue WHERE media_id=?", (mid,))
        c.execute("UPDATE posts SET media_id=0 WHERE media_id=?", (mid,))
        c.execute("UPDATE reports SET media_id=0 WHERE media_id=?", (mid,))
        del_media(c, [mid])
        log(c, "Media deleted", mid, ip)
        return self.out(200, {"ok": True})

    def a_reports(self, c, q):
        rows = c.execute("SELECT * FROM reports ORDER BY (status='open') DESC, id DESC LIMIT 60").fetchall()
        out = []
        for r in rows:
            try:
                snap = json.loads(r["snapshot"] or "{}")
            except ValueError:
                snap = {}
            out.append({"id": r["id"], "reporter": r["reporter"], "target": r["target"], "reason": r["reason"],
                        "status": r["status"], "ts": r["ts"], "message_id": r["message_id"],
                        "media_id": r["media_id"], "text": snap.get("text", ""), "kind": snap.get("kind", "text")})
        return self.out(200, {"ok": True, "reports": out})

    def a_report_action(self, c, d, ip):
        try:
            rid = int(d.get("id"))
        except (TypeError, ValueError):
            return self.err(400, "bad", "Bad request")
        r = c.execute("SELECT * FROM reports WHERE id=?", (rid,)).fetchone()
        if not r:
            return self.err(404, "nf", "Report not found")
        act = d.get("action")
        if act == "dismiss":
            c.execute("UPDATE reports SET status='dismissed' WHERE id=?", (rid,))
        elif act == "delete_message":
            if r["uid"]:        # দুজনের ফোন থেকেই মেসেজ মুছে যাবে
                for p in {r["reporter"], r["target"]}:
                    enqueue(c, p, "admin", "del", {}, r["uid"])
                c.execute("UPDATE mlog SET deleted=1 WHERE uid=?", (r["uid"],))
            c.execute("UPDATE reports SET status='message_deleted', media_id=0 WHERE id=?", (rid,))
        elif act == "ban":
            c.execute("UPDATE users SET banned=1 WHERE phone=?", (r["target"],))
            c.execute("DELETE FROM sessions WHERE phone=?", (r["target"],))
            c.execute("UPDATE reports SET status='banned' WHERE id=?", (rid,))
        else:
            return self.err(400, "bad", "Unknown action")
        log(c, "Report: " + str(act), rid, ip)
        return self.out(200, {"ok": True})

    def a_settings_get(self, c, q):
        return self.out(200, {"ok": True, "settings": {k: S(c, k) for k in DEFAULTS}})

    def a_settings_set(self, c, d, ip):
        changed = []
        for k, v in d.items():
            if k not in DEFAULTS:
                continue
            v = cut(str(v).strip(), 500)
            if k in ("registration_open", "maintenance", "media_enabled"):
                v = "1" if v in ("1", "true", "True") else "0"
            elif k != "notice":
                try:
                    v = str(max(0, int(float(v))))
                except ValueError:
                    return self.err(400, "bad", f"{k}: enter a number")
            c.execute("INSERT OR REPLACE INTO settings VALUES(?,?)", (k, v))
            changed.append(k)
        log(c, "Settings changed", ",".join(changed), ip)
        return self.out(200, {"ok": True, "settings": {k: S(c, k) for k in DEFAULTS}})

    def a_cleanup(self, c, d, ip):
        try:
            days = max(0, int(d.get("days", 0)))
        except (TypeError, ValueError):
            return self.err(400, "bad", "Enter the number of days")
        what = d.get("what", "messages")
        n = 0
        if what == "messages":
            n = queue_delete(c, "ts < ?", (now() - days * 86400,))
            n += c.execute("SELECT COUNT(*) FROM messages WHERE ts<?", (now() - days * 86400,)).fetchone()[0]
            purge_messages(c, "ts < ?", (now() - days * 86400,))
            c.execute("DELETE FROM mlog WHERE ts < ?", (now() - days * 86400,))
        elif what == "media":
            ids = [r["id"] for r in c.execute("SELECT id FROM media WHERE ts<? AND owner!='admin'", (now() - days * 86400,))]
            for i in ids:
                c.execute("DELETE FROM messages WHERE media_id=?", (i,))
                c.execute("DELETE FROM queue WHERE media_id=?", (i,))
            del_media(c, ids)
            n = len(ids)
        else:
            return self.err(400, "bad", "Unknown action")
        log(c, "Cleanup", f"{what} {days} days → {n}", ip)
        threading.Thread(target=vacuum, daemon=True).start()
        return self.out(200, {"ok": True, "deleted": n})

    def a_wipe(self, c, d, ip):
        """সবার মেসেজ হিস্টোরি মুছে সার্ভারের জায়গা ফাঁকা করা।
        what="server"   → সার্ভারে জমে থাকা সব মেসেজ/মিডিয়া মোছে।
        what="everyone" → তার সাথে সবার ফোন থেকেও চ্যাট ইতিহাস মোছার নির্দেশ পাঠায়।"""
        what = d.get("what", "server")
        if what not in ("server", "everyone"):
            return self.err(400, "bad", "Unknown action")
        n = c.execute("SELECT COUNT(*) FROM queue").fetchone()[0] + c.execute("SELECT COUNT(*) FROM messages").fetchone()[0]
        c.execute("DELETE FROM queue")
        c.execute("DELETE FROM messages")
        c.execute("DELETE FROM mlog")
        used = {r["media_id"] for r in c.execute("SELECT media_id FROM posts WHERE media_id>0")}
        used |= {r["media_id"] for r in c.execute("SELECT media_id FROM reports WHERE media_id>0")}
        del_media(c, [r["id"] for r in c.execute("SELECT id FROM media WHERE owner!='admin'") if r["id"] not in used])
        sweep_orphans(c)
        if what == "everyone":
            for u in c.execute("SELECT phone FROM users").fetchall():
                enqueue(c, u["phone"], "admin", "wipe", {})
        log(c, "All message history deleted", f"{what}, {n} items", ip)
        threading.Thread(target=vacuum, daemon=True).start()
        return self.out(200, {"ok": True, "deleted": n})

    # ---- অ্যাডমিন: সব মেসেজ দেখা / এডিট / মোছা ---------------------------------
    def a_chats(self, c, q):
        s = "%" + str(q.get("q", "")).strip().replace("%", "") + "%"
        off = max(0, int(q.get("offset", "0") or 0))
        rows = c.execute("""SELECT MIN(sender,receiver) a, MAX(sender,receiver) b, COUNT(*) n, MAX(ts) last,
                            SUM(deleted) dl FROM mlog WHERE sender LIKE ? OR receiver LIKE ?
                            GROUP BY a, b ORDER BY last DESC LIMIT 40 OFFSET ?""", (s, s, off)).fetchall()
        names = {r["phone"]: r["name"] for r in c.execute("SELECT phone,name FROM users")}
        return self.out(200, {"ok": True, "chats": [
            {"a": r["a"], "b": r["b"], "an": names.get(r["a"], ""), "bn": names.get(r["b"], ""),
             "n": r["n"], "last": r["last"], "deleted": r["dl"] or 0} for r in rows]})

    def a_chat(self, c, q):
        a, b = norm_phone(q.get("a")), norm_phone(q.get("b"))
        if not a or not b:
            return self.err(400, "phone", "Enter a valid number")
        off = max(0, int(q.get("offset", "0") or 0))
        rows = c.execute("""SELECT * FROM mlog WHERE (sender=? AND receiver=?) OR (sender=? AND receiver=?)
                            ORDER BY id DESC LIMIT 60 OFFSET ?""", (a, b, b, a, off)).fetchall()
        return self.out(200, {"ok": True, "msgs": [
            {"id": r["id"], "uid": r["uid"], "from": r["sender"], "to": r["receiver"], "kind": r["kind"], "text": r["text"],
             "fname": r["fname"], "ts": r["ts"], "edited": bool(r["edited"]), "deleted": bool(r["deleted"])}
            for r in reversed(rows)]})

    def a_msg_edit(self, c, d, ip):
        try:
            mid = int(d.get("id"))
        except (TypeError, ValueError):
            return self.err(400, "bad", "Bad request")
        text = cut(str(d.get("text", "")).strip(), MAX_TEXT)
        r = c.execute("SELECT * FROM mlog WHERE id=?", (mid,)).fetchone()
        if not r:
            return self.err(404, "nf", "Message not found")
        if not text and r["kind"] == "text":
            return self.err(400, "empty", "Message cannot be empty")
        c.execute("UPDATE mlog SET text=?, edited=1 WHERE id=?", (text, mid))
        q = c.execute("SELECT id,data FROM queue WHERE to_phone=? AND frm=? AND uid=? AND kind='msg'",
                      (r["receiver"], r["sender"], r["uid"])).fetchone()
        if q:      # প্রাপক এখনো না পেয়ে থাকলে কিউ-র লেখাই বদলে যায়
            try:
                dd = json.loads(q["data"])
            except ValueError:
                dd = {}
            dd["text"] = text
            c.execute("UPDATE queue SET data=? WHERE id=?", (json.dumps(dd, ensure_ascii=False), q["id"]))
        for p in (r["sender"], r["receiver"]):
            enqueue(c, p, "admin", "edit", {"text": text}, r["uid"])
        log(c, "Admin message edit", f"{r['sender']}→{r['receiver']}", ip)
        return self.out(200, {"ok": True})

    def a_msg_delete(self, c, d, ip):
        try:
            mid = int(d.get("id"))
        except (TypeError, ValueError):
            return self.err(400, "bad", "Bad request")
        r = c.execute("SELECT * FROM mlog WHERE id=?", (mid,)).fetchone()
        if not r:
            return self.err(404, "nf", "Message not found")
        queue_delete(c, "to_phone=? AND frm=? AND uid=? AND kind='msg'", (r["receiver"], r["sender"], r["uid"]))
        for p in (r["sender"], r["receiver"]):
            enqueue(c, p, "admin", "del", {}, r["uid"])
        c.execute("UPDATE mlog SET deleted=1 WHERE id=?", (mid,))
        log(c, "Admin message delete", f"{r['sender']}→{r['receiver']}", ip)
        return self.out(200, {"ok": True})

    def a_vacuum(self, c, d, ip):
        log(c, "VACUUM", "", ip)
        threading.Thread(target=vacuum, daemon=True).start()
        return self.out(200, {"ok": True})

    def a_password(self, c, d, ip):
        cur, new = str(d.get("current", ""))[:200], str(d.get("new", ""))[:200]
        if not admin_ok(cur):
            time.sleep(0.8)
            log(c, "Admin password change failed", "", ip)
            return self.err(401, "login", "Current admin password is wrong")
        if len(new) < 8:
            return self.err(400, "pw", "New admin password must be at least 8 characters")
        set_admin_password(new)
        c.execute("DELETE FROM admin_sessions")          # everyone must sign in again with the new password
        log(c, "Admin password changed", "", ip)
        return self.out(200, {"ok": True})

    def a_logout(self, c, d, ip):
        c.execute("DELETE FROM admin_sessions WHERE th=?", (tok_hash(self.headers.get("Authorization", "")[7:]),))
        return self.out(200, {"ok": True})

    def a_domain_get(self, c, q):
        return self.out(200, {"ok": True, "domain": get_domain(c), "detected": self.detected_base(),
                              "active": self.server_address(c)})

    def a_domain_set(self, c, d, ip):
        """অ্যাডমিন একবার সেট করলেই হয়। বদলাতে/মুছতে চাইলেও শুধু অ্যাডমিন পারে। খালি = অটো।"""
        if d.get("auto"):
            val = self.detected_base()           # 'এখনকার ঠিকানাই ব্যবহার করুন' বাটন
        else:
            val = normalize_domain(d.get("domain", ""))
        if val is None:
            return self.err(400, "domain", "ডোমেনটি ঠিক নয়। যেমন: server-738682.example.com অথবা https://mydomain.com")
        old = get_domain(c)
        set_domain(c, val)
        log(c, "Domain changed", f"{old or '(auto)'} -> {val or '(auto)'}", ip)
        return self.out(200, {"ok": True, "domain": val, "detected": self.detected_base(), "active": self.server_address(c)})

    def a_audit(self, c, q):
        rows = c.execute("SELECT ts,action,detail,ip FROM audit ORDER BY id DESC LIMIT 100").fetchall()
        return self.out(200, {"ok": True, "log": [dict(r) for r in rows]})


# register/login চলে auth-এর আগে, তাই আলাদা করে ধরা হয়
_orig_route = H.route


def _route(self, method):
    path = urlparse(self.path).path
    if method == "POST" and path in ("/register", "/login"):
        return self.do_auth_post(path)
    return _orig_route(self, method)


H.route = _route


def main():
    if "--set-admin-password" in sys.argv or "--hash-password" in sys.argv:
        p1 = getpass.getpass("New admin password (min 8 characters): ")
        if len(p1) < 8:
            print("Too short.")
            return
        if p1 != getpass.getpass("Repeat it: "):
            print("They do not match")
            return
        os.makedirs(os.path.dirname(os.path.abspath(ADMIN_FILE)), exist_ok=True)
        set_admin_password(p1)
        print(f"\nDone. The admin password is now stored (hashed) in {ADMIN_FILE} on this server only.\n")
        return
    d = os.path.dirname(os.path.abspath(DB_PATH))
    os.makedirs(d, exist_ok=True)
    os.makedirs(MEDIA_DIR, exist_ok=True)
    init_db()
    threading.Thread(target=cleaner, daemon=True).start()
    threading.Thread(target=fast_cleaner, daemon=True).start()
    threading.Thread(target=self_ping, daemon=True).start()

    class Srv(ThreadingHTTPServer):
        daemon_threads = True
        request_queue_size = 128

        def handle_error(self, request, client_address):      # ফোনের নেট কেটে গেলে লম্বা এরর ছাপে না, সার্ভার চলতেই থাকে
            exc = sys.exc_info()[1]
            if not isinstance(exc, (ConnectionResetError, BrokenPipeError, ConnectionAbortedError, TimeoutError)):
                print("connection error:", repr(exc))

    try:
        srv = Srv(("0.0.0.0", PORT), H)
    except OSError as e:
        print(f"❌ Port {PORT} could not be opened ({e}). Run on another port: PORT=8080 python server.py")
        return
    if admin_cred()[2] == "default":
        print("NOTE: the built-in admin password is still active. Change it from the app (Admin Panel > Settings > Change admin password)"
              " or run:  python server.py --set-admin-password")
    print(f"RG Ratul Relay Server v{VERSION} running: http://0.0.0.0:{PORT}  (database: {DB_PATH}, media: {MEDIA_DIR}/, admin password source: {admin_cred()[2]})")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("Server stopped")


if __name__ == "__main__":
    main()
