"""
LUMEA Beauty & Hair Studio Salon  -  Project UAS (PyQt6)

Alur halaman:
Registrasi -> Beranda -> (Haircut / Coloring / Creambath / Manicure)
Appointment: Pilih layanan -> Pilih jadwal -> Pembayaran -> Pembayaran berhasil
Profil (data akun + janji aktif + nomor antrean)
Admin (tombol 'Masuk sebagai admin' di halaman registrasi): lihat semua antrean & pengguna,
  dan KONFIRMASI PEMBAYARAN. Pelanggan baru bisa lanjut ke nomor antrean setelah admin
  menekan 'Konfirmasi pembayaran' (status lunas).

Penyimpanan data: file CSV di folder  data/  (tanpa database), bisa dibuka langsung di Excel:
  data/pengguna.csv  -> semua yang login/daftar
  data/antrean.csv   -> semua antrean yang sudah dibayar
  data/pembayaran.csv-> permintaan pembayaran (menunggu / lunas / ditolak / dibatalkan)

Gambar diletakkan di folder  assets/  (lihat assets/README.txt).
Kalau gambar belum ada, aplikasi tetap jalan dan menampilkan kotak placeholder.
"""
import csv
import json
import os
import sys
import re
import math
import time
import uuid
import shutil
import tempfile
import datetime as dt
from collections import defaultdict
from pathlib import Path

from PyQt6.QtCore import Qt, pyqtSignal, QRectF, QUrl, QTimer
from PyQt6.QtGui import QPixmap, QPainter, QPainterPath, QColor, QFont, QDesktopServices
from PyQt6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QFrame, QLabel, QPushButton, QLineEdit,
    QVBoxLayout, QHBoxLayout, QGridLayout, QStackedWidget, QScrollArea,
    QCheckBox, QRadioButton, QButtonGroup, QMessageBox, QGraphicsDropShadowEffect,
    QInputDialog, QFileDialog, QTableWidget, QTableWidgetItem, QHeaderView, QAbstractItemView,
)

# ----------------------------------------------------------------- konstanta
BASE = Path(__file__).resolve().parent
ASSETS = BASE / "assets"

BG = "#F7EFEA"
MAROON = "#3A2230"
CARD = "#E8CFC4"
ROSE = "#9C6B7A"
TEXT = "#2B1B22"
SOFT = "#FAF1EC"
WHITE = "#FFFFFF"

SERIF = "'Playfair Display','Cormorant Garamond','Georgia','Times New Roman',serif"
SANS = "'Poppins','Segoe UI','Arial',sans-serif"

DAYS = ["Senin", "Selasa", "Rabu", "Kamis", "Jumat", "Sabtu", "Minggu"]
DAY_ABBR = ["Sen", "Sel", "Rab", "Kam", "Jum", "Sab", "Min"]
MONTHS = ["Jan", "Feb", "Mar", "Apr", "Mei", "Jun", "Jul", "Agu", "Sep", "Okt", "Nov", "Des"]

SERVICES = [  # nama, deskripsi, harga, menit
    ("Potong Rambut", "Konsultasi, cuci potong, styling", 85000, 45),
    ("Creambath", "Krim dan pijat kepala", 120000, 60),
    ("Facial", "Pembersihan dan perawatan wajah", 150000, 60),
    ("Manicure", "Perawatan kuku tangan", 75000, 45),
]
COLORING = [
    ("Retouch Akar", "Warna akar rambut yang mulai tumbuh", 250000, 90),
    ("Warna Penuh", "Satu warna dari akar hingga ujung", 450000, 120),
    ("Highlight", "Aksen warna pada helaian pilihan", 650000, 150),
    ("Balayage", "Gradasi warna yang natural", 850000, 180),
]
HAIRCUT_LEFT = ["Butterfly Cut", "Layer Cut", "Feather Cut", "Face Framing Layers",
                "Curtain Bangs with Layers", "U-Cut"]
HAIRCUT_RIGHT = ["Blunt Cut (Lob)", "Wavy Cut", "Shag Cut", "Bob Cut with Bangs",
                 "Straight Cut", "Stacked Bob"]

HOURS = list(range(9, 21))      # jam mulai 09 - 20 (tutup 21.00)
BREAK_HOURS = {12, 18}          # istirahat
QUOTA = 3                       # maks. pelanggan per sesi

# ----------------------------------------------------------------- penyimpanan CSV (pengganti database)
ADMIN_PASSWORD = "admin123"          # <- GANTI sesuai keinginan
CONFIG_FILE = BASE / "config.txt"      # isinya satu baris:  DATA_DIR=D:/folder/bersama
SESSION_FILE = BASE / "sesi_login.json"  # akun yang terakhir login di LAPTOP INI (lokal, tidak dibagikan)


def _read_data_dir():
    """Lokasi folder data: variabel LUMEA_DATA_DIR > config.txt > folder data/ di samping main.py."""
    env = os.environ.get("LUMEA_DATA_DIR")
    if env:
        return Path(env)
    if CONFIG_FILE.exists():
        for line in CONFIG_FILE.read_text(encoding="utf-8").splitlines():
            if line.strip().lower().startswith("data_dir="):
                p = line.split("=", 1)[1].strip().strip('"')
                if p:
                    return Path(p)
    return BASE / "data"


def _set_paths(path):
    global DATA_DIR, USERS_CSV, QUEUE_CSV, PAY_CSV
    DATA_DIR = Path(path)
    USERS_CSV, QUEUE_CSV, PAY_CSV = (DATA_DIR / n for n in ("pengguna.csv", "antrean.csv", "pembayaran.csv"))


def set_data_dir(path):
    """Pindahkan lokasi data (mis. ke folder bersama) dan ingat di config.txt."""
    _set_paths(path)
    CONFIG_FILE.write_text(f"DATA_DIR={path}\n", encoding="utf-8")


_set_paths(_read_data_dir())
USER_FIELDS = ["waktu_login", "nama", "email", "no_hp"]
QUEUE_FIELDS = ["waktu_bayar", "nomor_antrean", "nama", "email", "no_hp", "tanggal",
                "jam_mulai", "jam_selesai", "layanan", "total"]
PAY_FIELDS = ["id", "waktu_dibuat", "nama", "email", "no_hp", "tanggal", "jam_mulai", "jam_selesai",
              "layanan", "total", "status", "nomor_antrean", "waktu_konfirmasi", "catatan"]
# Pemisah ';' dan encoding utf-8-sig supaya Excel (Windows Indonesia) langsung membaca kolom dengan benar.
CSV_DELIM = ";"


class FileLock:
    """Kunci sederhana berbasis file (data/.lock) supaya 2 laptop tidak menulis CSV bersamaan.
    Bisa dipakai bersarang (re-entrant) di proses yang sama."""
    depth = 0

    def __enter__(self):
        if FileLock.depth == 0:
            DATA_DIR.mkdir(parents=True, exist_ok=True)
            lock = DATA_DIR / ".lock"
            end = time.time() + 5
            while True:
                try:
                    os.close(os.open(str(lock), os.O_CREAT | os.O_EXCL | os.O_WRONLY))
                    break
                except FileExistsError:
                    try:                                   # kunci basi (aplikasi crash) -> buang
                        if time.time() - lock.stat().st_mtime > 10:
                            lock.unlink()
                            continue
                    except OSError:
                        pass
                    if time.time() > end:
                        break                              # tetap lanjut daripada macet selamanya
                    time.sleep(0.05)
        FileLock.depth += 1
        return self

    def __exit__(self, *exc):
        FileLock.depth -= 1
        if FileLock.depth == 0:
            try:
                (DATA_DIR / ".lock").unlink()
            except OSError:
                pass


_CACHE = {}


def append_csv(path, fields, row):
    with FileLock():
        is_new = not path.exists()
        with open(path, "a", newline="", encoding="utf-8-sig") as f:
            w = csv.DictWriter(f, fieldnames=fields, delimiter=CSV_DELIM)
            if is_new:
                w.writeheader()
            w.writerow(row)


def write_csv(path, fields, rows):
    """Tulis ulang seluruh file (dipakai untuk mengubah status pembayaran)."""
    with FileLock():
        tmp = path.with_suffix(".tmp")
        with open(tmp, "w", newline="", encoding="utf-8-sig") as f:
            w = csv.DictWriter(f, fieldnames=fields, delimiter=CSV_DELIM, extrasaction="ignore")
            w.writeheader()
            w.writerows(rows)
        os.replace(tmp, path)


def read_csv(path):
    """Baca CSV. Kalau file sedang terkunci (mis. dibuka Excel), pakai data terakhir yang berhasil dibaca."""
    if not path.exists():
        return []
    for _ in range(3):
        try:
            with open(path, newline="", encoding="utf-8-sig") as f:
                rows = list(csv.DictReader(f, delimiter=CSV_DELIM))
            _CACHE[str(path)] = rows
            return rows
        except PermissionError:
            time.sleep(0.1)
    return _CACHE.get(str(path), [])


def safe_append(parent, path, fields, row):
    """Simpan 1 baris. Kalau file sedang dibuka di Excel, tampilkan pesan dan kembalikan False."""
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        append_csv(path, fields, row)
        return True
    except PermissionError:
        QMessageBox.warning(parent, "File sedang dibuka",
                            f"Tutup file {path.name} di Excel terlebih dahulu, lalu coba lagi.")
        return False


def hp_to_csv(phone):
    return f'="{phone}"'        # supaya angka 0 di depan tidak hilang saat dibuka di Excel


def hp_from_csv(text):
    m = re.fullmatch(r'="(.*)"', text or "")
    return m.group(1) if m else (text or "")


def export_xlsx():
    """Buat laporan Excel asli (.xlsx) dari CSV: sheet 'Antrean', 'Pengguna', 'Pembayaran'. Butuh: pip install openpyxl"""
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Font, PatternFill

    hp = lambda r: hp_from_csv(r["no_hp"])
    total = lambda r: int(r["total"] or 0)
    sheets = [
        ("Antrean", QUEUE_CSV, ["Antrean", "Nama", "Email", "No. HP", "Tanggal", "Jam", "Layanan", "Total (Rp)", "Waktu bayar"],
         lambda r: [r["nomor_antrean"], r["nama"], r["email"], hp(r), r["tanggal"],
                    f"{r['jam_mulai']} - {r['jam_selesai']}", r["layanan"], total(r), r["waktu_bayar"]]),
        ("Pengguna", USERS_CSV, ["Waktu login", "Nama", "Email", "No. HP"],
         lambda r: [r["waktu_login"], r["nama"], r["email"], hp(r)]),
        ("Pembayaran", PAY_CSV, ["ID", "Waktu dibuat", "Nama", "Layanan", "Total (Rp)", "Status", "Antrean", "Waktu konfirmasi"],
         lambda r: [r["id"], r["waktu_dibuat"], r["nama"], r["layanan"], total(r), r["status"],
                    r["nomor_antrean"], r["waktu_konfirmasi"]]),
    ]
    wb = Workbook()
    wb.remove(wb.active)
    for title, src, head, conv in sheets:
        sheet = wb.create_sheet(title)
        sheet.append(head)
        for r in read_csv(src):
            sheet.append(conv(r))
        if title == "Antrean":
            for row in sheet.iter_rows(min_row=2, min_col=8, max_col=8):
                row[0].number_format = "#,##0"
        for c in sheet[1]:
            c.font = Font(bold=True, color="FFFFFF")
            c.fill = PatternFill("solid", fgColor="39212D")
            c.alignment = Alignment(horizontal="center")
        for col in sheet.columns:
            width = max(len(str(c.value or "")) for c in col) + 3
            sheet.column_dimensions[col[0].column_letter].width = min(max(width, 10), 45)
        sheet.freeze_panes = "A2"
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    path = DATA_DIR / "laporan_lumea.xlsx"
    wb.save(path)
    return path


def now_text():
    return dt.datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def load_bookings():
    """Bangun ulang kuota per sesi dari antrean.csv (supaya kuota tetap ingat setelah aplikasi ditutup)."""
    bookings = defaultdict(int)
    for r in read_csv(QUEUE_CSV):
        try:
            d = dt.date.fromisoformat(r["tanggal"])
            h1, h2 = int(r["jam_mulai"][:2]), int(r["jam_selesai"][:2])
        except (ValueError, KeyError):
            continue
        for h in range(h1, h2):
            bookings[(d, h)] += 1
    return bookings


QUEUE_PREFIX = "A"          # format nomor antrean: A01, A02, ... (ganti "A-" kalau mau tampil A-01)


def next_queue_number(tanggal):
    """Nomor antrean berikutnya untuk tanggal janji tertentu (format ISO 'YYYY-MM-DD').
    Setiap tanggal mulai lagi dari 1, jadi hari baru = A01 lagi."""
    nums = []
    for r in read_csv(QUEUE_CSV):
        if (r.get("tanggal") or "").strip() != str(tanggal):
            continue
        m = re.search(r"(\d+)$", r.get("nomor_antrean", ""))
        if m:
            nums.append(int(m.group(1)))
    return max(nums, default=0) + 1


def format_queue(n):
    return f"{QUEUE_PREFIX}{n:02d}"


# ----------------------------------------------------------------- akun & janji temu yang tersimpan
def save_session(user):
    try:
        SESSION_FILE.write_text(json.dumps(user, ensure_ascii=False), encoding="utf-8")
    except OSError:
        pass


def load_session():
    try:
        u = json.loads(SESSION_FILE.read_text(encoding="utf-8"))
        if all(u.get(k) for k in ("name", "email", "phone")):
            return u
    except (OSError, ValueError, AttributeError):
        pass
    return None


def clear_session():
    try:
        SESSION_FILE.unlink()
    except OSError:
        pass


def appt_from_row(row):
    h1, h2 = int(row["jam_mulai"][:2]), int(row["jam_selesai"][:2])
    return {"date": dt.date.fromisoformat(row["tanggal"]), "hour": h1, "sessions": h2 - h1,
            "names": row["layanan"].split(", "), "total": int(row["total"] or 0), "queue": row["nomor_antrean"]}


def load_appointment(email):
    """Janji temu aktif (belum lewat) milik email ini, dibaca dari antrean.csv. Kalau ada banyak, yang terakhir dibayar."""
    now = dt.datetime.now()
    best = None
    for r in read_csv(QUEUE_CSV):
        if (r.get("email") or "").strip().lower() != (email or "").strip().lower():
            continue
        try:
            a = appt_from_row(r)
        except (ValueError, KeyError):
            continue
        end = dt.datetime.combine(a["date"], dt.time()) + dt.timedelta(hours=a["hour"] + a["sessions"])
        if end <= now:
            continue
        if best is None or r.get("waktu_bayar", "") >= best[0]:
            best = (r.get("waktu_bayar", ""), a)
    return best[1] if best else None


# ----------------------------------------------------------------- verifikasi pembayaran
def new_pay_id():
    return "PAY-" + uuid.uuid4().hex[:6].upper()


def find_payment(pay_id):
    for r in read_csv(PAY_CSV):
        if r.get("id") == pay_id:
            return r
    return None


def update_payment(pay_id, only_if=None, **changes):
    """Ubah 1 baris pembayaran. only_if: hanya ubah kalau status sekarang = nilai ini. Mengembalikan baris/None."""
    with FileLock():
        rows = read_csv(PAY_CSV)
        for r in rows:
            if r.get("id") == pay_id:
                if only_if and r.get("status") != only_if:
                    return None
                r.update(changes)
                write_csv(PAY_CSV, PAY_FIELDS, rows)
                return r
    return None


def approve_payment(pay_id):
    """Dipanggil admin: tandai lunas + masukkan ke antrean.csv. Mengembalikan (berhasil, pesan)."""
    with FileLock():
        row = find_payment(pay_id)
        if row is None:
            return False, "Data pembayaran tidak ditemukan."
        if row["status"] != "menunggu":
            return False, f"Pembayaran ini sudah berstatus '{row['status']}'."
        d = dt.date.fromisoformat(row["tanggal"])
        h1, h2 = int(row["jam_mulai"][:2]), int(row["jam_selesai"][:2])
        bookings = load_bookings()
        if any(bookings[(d, h)] >= QUOTA for h in range(h1, h2)):
            update_payment(pay_id, status="ditolak", waktu_konfirmasi=now_text(),
                           catatan="Sesi sudah penuh, hubungi admin untuk refund/ganti jadwal")
            return False, "Sesi sudah penuh, pembayaran otomatis ditolak."
        number = format_queue(next_queue_number(row["tanggal"]))
        qrow = {"waktu_bayar": now_text(), "nomor_antrean": number, "nama": row["nama"], "email": row["email"],
                "no_hp": row["no_hp"], "tanggal": row["tanggal"], "jam_mulai": row["jam_mulai"],
                "jam_selesai": row["jam_selesai"], "layanan": row["layanan"], "total": row["total"]}
        append_csv(QUEUE_CSV, QUEUE_FIELDS, qrow)
        update_payment(pay_id, status="lunas", nomor_antrean=number, waktu_konfirmasi=now_text(), catatan="")
        return True, f"Pembayaran {pay_id} lunas. Nomor antrean: {number}"


# ----------------------------------------------------------------- helper umum
def rupiah(n):
    return "Rp " + f"{n:,}".replace(",", ".")


def fmt_minutes(m):
    if m < 60:
        return f"{m} mnt"
    h, r = divmod(m, 60)
    if r == 0:
        return f"{h} jam"
    if r == 30:
        return f"{h},5 jam"
    return f"{h} jam {r} mnt"


def fmt_date(d):
    return f"{DAYS[d.weekday()]}, {d.day} {MONTHS[d.month - 1]} {d.year}"


def find_asset(stem):
    for ext in (".png", ".jpg", ".jpeg", ".webp"):
        p = ASSETS / (stem + ext)
        if p.exists():
            return p
    return None


def slug(text):
    return re.sub(r"[^a-z0-9]+", "_", text.lower()).strip("_")


def make_pix(stem, w, h, radius=0, caption=None, fill_missing=True, missing_text=None):
    """Muat gambar dari assets/, crop sesuai ukuran, sudut membulat, opsional caption."""
    out = QPixmap(w, h)
    out.fill(Qt.GlobalColor.transparent)
    p = QPainter(out)
    p.setRenderHints(QPainter.RenderHint.Antialiasing
                     | QPainter.RenderHint.SmoothPixmapTransform
                     | QPainter.RenderHint.TextAntialiasing)
    path = QPainterPath()
    path.addRoundedRect(QRectF(0, 0, w, h), radius, radius)
    p.setClipPath(path)

    src = None
    f = find_asset(stem)
    if f:
        src = QPixmap(str(f))
        if src.isNull():
            src = None
    if src:
        s = src.scaled(w, h, Qt.AspectRatioMode.KeepAspectRatioByExpanding,
                       Qt.TransformationMode.SmoothTransformation)
        p.drawPixmap((w - s.width()) // 2, (h - s.height()) // 2, s)
    elif fill_missing:
        p.fillRect(0, 0, w, h, QColor("#D9BDB0"))
        p.setPen(QColor(MAROON))
        p.setFont(QFont("Segoe UI", 9))
        p.drawText(QRectF(4, 4, w - 8, h - 8), Qt.AlignmentFlag.AlignCenter,
                   missing_text or f"{stem}\n(taruh di assets/)")
    else:
        p.setPen(QColor(MAROON))
        p.setFont(QFont("Segoe UI Emoji", int(min(w, h) * 0.35)))
        p.drawText(QRectF(0, 0, w, h), Qt.AlignmentFlag.AlignCenter, missing_text or "")
    p.setClipping(False)

    if caption:
        p.setFont(QFont("Georgia", 8))
        fm = p.fontMetrics()
        text = fm.elidedText(caption, Qt.TextElideMode.ElideRight, int(w - 28))
        tw = fm.horizontalAdvance(text) + 16
        th = fm.height() + 6
        rect = QRectF((w - tw) / 2, h - th - 8, tw, th)
        p.setBrush(QColor(BG))
        p.setPen(Qt.PenStyle.NoPen)
        p.drawRoundedRect(rect, th / 2, th / 2)
        p.setPen(QColor(TEXT))
        p.drawText(rect, Qt.AlignmentFlag.AlignCenter, text)
    p.end()
    return out


def pix_label(stem, w, h, radius=0, caption=None, fill_missing=True, missing_text=None):
    lab = QLabel()
    lab.setPixmap(make_pix(stem, w, h, radius, caption, fill_missing, missing_text))
    lab.setFixedSize(w, h)
    lab.setStyleSheet("background:transparent;")
    return lab


def lbl(text, size=14, color=TEXT, serif=False, bold=False, wrap=False, align=None):
    l = QLabel(text)
    l.setWordWrap(wrap)
    l.setStyleSheet(
        f"color:{color}; font-size:{size}px; font-family:{SERIF if serif else SANS};"
        f"font-weight:{'600' if bold else '400'}; background:transparent;")
    if align:
        l.setAlignment(align)
    return l


def card(name, bg, radius=24, border=None):
    f = QFrame()
    f.setObjectName(name)
    b = f"border:1px solid {border};" if border else "border:none;"
    f.setStyleSheet(f"QFrame#{name}{{background:{bg}; border-radius:{radius}px; {b}}}")
    return f


def button(text, kind="primary", h=44):
    b = QPushButton(text)
    b.setFixedHeight(h)
    b.setCursor(Qt.CursorShape.PointingHandCursor)
    if kind == "primary":
        b.setStyleSheet(
            f"QPushButton{{background:{MAROON}; color:{BG}; border:none; border-radius:{h // 2}px;"
            f"font-family:{SERIF}; font-size:15px; padding:0 22px;}}"
            f"QPushButton:hover{{background:#55344A;}}"
            f"QPushButton:disabled{{background:#BBA9B1;}}")
    else:
        b.setStyleSheet(
            f"QPushButton{{background:transparent; color:{MAROON}; border:1.5px solid {MAROON};"
            f"border-radius:{h // 2}px; font-family:{SERIF}; font-size:15px; padding:0 22px;}}"
            f"QPushButton:hover{{background:#EFDDD5;}}")
    return b


def shadow(widget, blur=18, alpha=45):
    eff = QGraphicsDropShadowEffect(widget)
    eff.setBlurRadius(blur)
    eff.setOffset(0, 4)
    eff.setColor(QColor(0, 0, 0, alpha))
    widget.setGraphicsEffect(eff)


def logo_widget(h=34):
    f = find_asset("logo")
    if f:
        pm = QPixmap(str(f)).scaledToHeight(h, Qt.TransformationMode.SmoothTransformation)
        l = QLabel()
        l.setPixmap(pm)
        l.setStyleSheet("background:transparent;")
        return l
    w = QWidget()
    w.setStyleSheet("background:transparent;")
    v = QVBoxLayout(w)
    v.setContentsMargins(0, 0, 0, 0)
    v.setSpacing(0)
    v.addWidget(lbl("LUMEA", int(h * 0.95), BG, serif=True), 0, Qt.AlignmentFlag.AlignHCenter)
    v.addWidget(lbl("beauty and hair studio salon", max(7, int(h * 0.2)), BG, serif=True),
                0, Qt.AlignmentFlag.AlignHCenter)
    return w


class PillInput(QFrame):
    def __init__(self, icon, placeholder, readonly=False):
        super().__init__()
        self.setObjectName("pill")
        self.setFixedHeight(46)
        self.setStyleSheet("QFrame#pill{background:#FFFFFF; border:1px solid #E6D6CE; border-radius:23px;}")
        h = QHBoxLayout(self)
        h.setContentsMargins(16, 0, 16, 0)
        h.setSpacing(10)
        h.addWidget(lbl(icon, 16, MAROON))
        self.edit = QLineEdit()
        self.edit.setPlaceholderText(placeholder)
        self.edit.setReadOnly(readonly)
        self.edit.setStyleSheet(f"border:none; background:transparent; font-size:14px;"
                                f"font-family:{SANS}; color:{TEXT};")
        h.addWidget(self.edit, 1)


def stepper(active):
    w = QWidget()
    w.setStyleSheet("background:transparent;")
    h = QHBoxLayout(w)
    h.setContentsMargins(0, 0, 0, 0)
    h.setSpacing(8)
    names = ["Layanan", "Tanggal & sesi", "Pembayaran", "Nomor antrean"]
    for i, n in enumerate(names):
        c = QLabel(str(i + 1))
        c.setFixedSize(24, 24)
        c.setAlignment(Qt.AlignmentFlag.AlignCenter)
        if i <= active:
            c.setStyleSheet(f"background:{MAROON}; color:{BG}; border-radius:12px; font-size:11px;")
        else:
            c.setStyleSheet(f"background:{CARD}; color:{MAROON}; border-radius:12px; font-size:11px;")
        h.addWidget(c)
        h.addWidget(lbl(n, 12, TEXT, bold=(i == active)))
        if i < len(names) - 1:
            line = QFrame()
            line.setFixedHeight(1)
            line.setMinimumWidth(30)
            line.setStyleSheet("background:#D8C3BA;")
            h.addWidget(line, 1)
    return w


def add_row(layout, key):
    """Baris ringkasan 'kunci ...... nilai'. Mengembalikan label nilai."""
    row = QHBoxLayout()
    row.addWidget(lbl(key, 12, "#6B5560"))
    v = lbl("-", 12, TEXT, bold=True, wrap=True, align=Qt.AlignmentFlag.AlignRight)
    row.addWidget(v, 1)
    layout.addLayout(row)
    return v


def summary_card(name, width, title):
    """Kartu ringkasan putih di sisi kanan. Mengembalikan (kartu, layout isinya)."""
    c = card(name, WHITE, 22, "#EADBD2")
    c.setFixedWidth(width)
    v = QVBoxLayout(c)
    v.setContentsMargins(22, 20, 22, 22)
    v.setSpacing(10)
    v.addWidget(lbl(title, 20, TEXT, serif=True))
    return c, v


def side_column(widget, top=0):
    col = QVBoxLayout()
    if top:
        col.addSpacing(top)
    col.addWidget(widget)
    col.addStretch(1)
    return col


def total_row(layout):
    row = QHBoxLayout()
    row.addWidget(lbl("Total", 12, "#6B5560"))
    value = lbl("Rp 0", 20, MAROON, serif=True, align=Qt.AlignmentFlag.AlignRight)
    row.addWidget(value, 1)
    layout.addLayout(row)
    return value


def time_range(hour, sessions):
    return f"{hour:02d}.00 - {hour + sessions:02d}.00"


def csv_guard(fn):
    """Kalau CSV sedang dibuka di Excel (PermissionError), tampilkan pesan, bukan crash."""
    def wrapper(self, *_):
        try:
            return fn(self)
        except PermissionError:
            QMessageBox.warning(self, "File sedang dibuka", "Tutup file CSV di Excel terlebih dahulu, lalu coba lagi.")
    return wrapper


CHECK_CSS = ("QCheckBox::indicator{width:18px;height:18px;border:1.5px solid #9C6B7A;border-radius:4px;background:white;}"
             f"QCheckBox::indicator:checked{{background:{MAROON};}}")


def scrollable(widget):
    sa = QScrollArea()
    sa.setWidgetResizable(True)
    sa.setFrameShape(QFrame.Shape.NoFrame)
    sa.setStyleSheet(f"QScrollArea{{background:{BG}; border:none;}}")
    sa.setWidget(widget)
    return sa


class Page(QWidget):
    """Dasar semua halaman."""
    def __init__(self):
        super().__init__()
        self.setObjectName("page")
        self.setAttribute(Qt.WidgetAttribute.WA_StyledBackground, True)
        self.setStyleSheet(f"QWidget#page{{background:{BG};}}")
        self.root = QVBoxLayout(self)
        self.root.setContentsMargins(54, 24, 54, 40)
        self.root.setSpacing(18)

    def title_row(self, icon, title):
        row = QHBoxLayout()
        row.setSpacing(12)
        ic = QLabel(icon)
        ic.setFixedSize(46, 46)
        ic.setAlignment(Qt.AlignmentFlag.AlignCenter)
        ic.setStyleSheet(f"background:{CARD}; border-radius:12px; color:{MAROON}; font-size:20px;")
        row.addWidget(ic)
        row.addWidget(lbl(title, 38, MAROON, serif=True))
        row.addStretch(1)
        return row


# ----------------------------------------------------------------- navbar & footer
class Navbar(QFrame):
    go = pyqtSignal(str)

    GROUP = {"home": "home", "haircut": "home", "coloring": "home", "creambath": "home",
             "manicure": "home", "services": "services", "schedule": "services",
             "payment": "services", "success": "services", "profile": "profile"}

    def __init__(self):
        super().__init__()
        self.setObjectName("navbar")
        self.setFixedHeight(76)
        self.setStyleSheet(f"QFrame#navbar{{background:{MAROON};}}")
        h = QHBoxLayout(self)
        h.setContentsMargins(40, 0, 40, 0)
        h.addWidget(logo_widget(34))
        h.addStretch(1)
        self.links = {}
        for text, key in [("Beranda", "home"), ("Appointment", "services"), ("Profil", "profile")]:
            b = QPushButton(text)
            b.setCursor(Qt.CursorShape.PointingHandCursor)
            b.clicked.connect(lambda _=False, k=key: self.go.emit(k))
            self.links[key] = b
            h.addWidget(b)
        h.addStretch(2)
        self.highlight("home")

    def set_links_visible(self, visible):
        for b in self.links.values():
            b.setVisible(visible)

    def highlight(self, page):
        active = self.GROUP.get(page)
        for key, b in self.links.items():
            color = CARD if key == active else BG
            under = "border-bottom:2px solid #E8CFC4;" if key == active else "border-bottom:2px solid transparent;"
            b.setStyleSheet(
                f"QPushButton{{color:{color}; background:transparent; border:none; {under}"
                f"font-family:{SERIF}; font-size:17px; padding:6px 22px;}}"
                f"QPushButton:hover{{color:{CARD};}}")


class Footer(QFrame):
    def __init__(self):
        super().__init__()
        self.setObjectName("footer")
        self.setFixedHeight(54)
        self.setStyleSheet(f"QFrame#footer{{background:{MAROON};}}")
        h = QHBoxLayout(self)
        h.setContentsMargins(90, 0, 40, 0)
        h.addWidget(lbl("LUMEA Beauty & Hair Studio Salon", 13, BG, serif=True))
        h.addStretch(1)
        h.addWidget(lbl("JL. Sawunggaling baru, no 14 . Buka 09.00 - 21.00", 13, BG, serif=True))


# ----------------------------------------------------------------- 1. Registrasi
class RegisterPage(Page):
    def __init__(self, app):
        super().__init__()
        self.app = app
        self.root.addStretch(1)
        row = QHBoxLayout()
        row.addStretch(1)

        box = card("regCard", SOFT, 36, "#EADBD2")
        h = QHBoxLayout(box)
        h.setContentsMargins(0, 0, 40, 0)
        h.setSpacing(36)

        left = card("regLeft", MAROON, 36)
        left.setFixedSize(300, 340)
        lv = QVBoxLayout(left)
        lv.addWidget(logo_widget(64), 0, Qt.AlignmentFlag.AlignCenter)
        h.addWidget(left)

        form = QVBoxLayout()
        form.setSpacing(14)
        form.addSpacing(26)
        form.addWidget(lbl("Daftar Akun", 32, MAROON, serif=True, align=Qt.AlignmentFlag.AlignHCenter))
        form.addWidget(lbl("Buat akun untuk menikmati layanan LUMEA", 13, TEXT, serif=True,
                           align=Qt.AlignmentFlag.AlignHCenter))
        self.in_name = PillInput("👤", "Nama Lengkap")
        self.in_email = PillInput("✉", "Email")
        self.in_phone = PillInput("☎", "Nomor HP")
        for w in (self.in_name, self.in_email, self.in_phone):
            w.setMinimumWidth(360)
            form.addWidget(w)
        b = button("Daftar Akun")
        b.clicked.connect(self.submit)
        form.addWidget(b)
        form.addSpacing(26)
        h.addLayout(form)

        row.addWidget(box)
        row.addStretch(1)
        self.root.addLayout(row)
        self.root.addStretch(1)

        adm = QPushButton("Masuk sebagai admin")
        adm.setCursor(Qt.CursorShape.PointingHandCursor)
        adm.setStyleSheet(f"QPushButton{{color:{ROSE}; background:transparent; border:none; "
                          f"font-family:{SANS}; font-size:12px; text-decoration:underline;}}"
                          f"QPushButton:hover{{color:{MAROON};}}")
        adm.clicked.connect(self.open_admin)
        self.root.addWidget(adm, 0, Qt.AlignmentFlag.AlignRight)

    def open_admin(self):
        pw, ok = QInputDialog.getText(self, "Login Admin", "Password admin:", QLineEdit.EchoMode.Password)
        if not ok:
            return
        if pw != ADMIN_PASSWORD:
            QMessageBox.warning(self, "Password salah", "Password admin tidak cocok.")
            return
        self.app.state["is_admin"] = True
        self.app.go("admin")

    def clear(self):
        for w in (self.in_name, self.in_email, self.in_phone):
            w.edit.clear()

    def submit(self):
        name = self.in_name.edit.text().strip()
        email = self.in_email.edit.text().strip()
        phone = self.in_phone.edit.text().strip()
        if not name or not email or not phone:
            QMessageBox.warning(self, "Data belum lengkap", "Nama, email, dan nomor HP wajib diisi.")
            return
        if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
            QMessageBox.warning(self, "Email tidak valid", "Periksa kembali penulisan email kamu.")
            return
        digits = re.sub(r"[\s\-+]", "", phone)
        if not digits.isdigit() or len(digits) < 9:
            QMessageBox.warning(self, "Nomor HP tidak valid", "Masukkan nomor HP yang benar (angka saja).")
            return
        row = {"waktu_login": now_text(), "nama": name, "email": email, "no_hp": hp_to_csv(phone)}
        if not safe_append(self, USERS_CSV, USER_FIELDS, row):
            return
        user = {"name": name, "email": email, "phone": phone}
        self.app.state["user"] = user
        self.app.state["appointment"] = load_appointment(email)     # janji lama (kalau ada) muncul lagi
        save_session(user)                                          # ingat akun walau aplikasi ditutup
        self.app.go("home")


# ----------------------------------------------------------------- 2. Beranda
class HomePage(Page):
    def __init__(self, app):
        super().__init__()
        self.app = app
        self.root.setContentsMargins(54, 40, 54, 30)
        row = QHBoxLayout()
        row.setSpacing(20)

        left = QVBoxLayout()
        left.setSpacing(14)
        left.addWidget(lbl("BEAUTY & HAIR STUDIO SALON", 13, "#A0646E"))
        title = lbl("A little care, a timeless beauty.", 58, TEXT, serif=True, wrap=True)
        title.setMaximumWidth(560)
        left.addWidget(title)
        left.addSpacing(10)
        left.addWidget(lbl("Layanan Informasi", 14, TEXT, serif=True))

        chips = QHBoxLayout()
        chips.setSpacing(12)
        for icon, name, key in [("✂", "Haircut", "haircut"), ("💧", "Coloring", "coloring"),
                                ("❀", "Creambath", "creambath"), ("✦", "Manicure", "manicure")]:
            b = QPushButton(f"  {icon}   {name}")
            b.setCursor(Qt.CursorShape.PointingHandCursor)
            b.setStyleSheet(
                f"QPushButton{{background:{WHITE}; color:{TEXT}; border:none; border-radius:16px;"
                f"font-family:{SERIF}; font-size:17px; padding:14px 18px;}}"
                f"QPushButton:hover{{background:#F3E3DB;}}")
            shadow(b)
            b.clicked.connect(lambda _=False, k=key: self.app.go(k))
            chips.addWidget(b)
        chips.addStretch(1)
        left.addLayout(chips)
        left.addSpacing(18)

        info = QHBoxLayout()
        info.setSpacing(60)
        info.addWidget(lbl("Jam Buka : 09.00 - 21.00 WIB", 14, TEXT, serif=True))
        info.addWidget(lbl("Kontak : 0812 4451 7546", 14, TEXT, serif=True))
        info.addStretch(1)
        left.addLayout(info)

        cta = button("Buat janji sekarang", h=46)
        cta.setMaximumWidth(240)
        cta.clicked.connect(lambda: self.app.go("services"))
        left.addSpacing(10)
        left.addWidget(cta)
        left.addStretch(1)

        row.addLayout(left, 3)
        row.addWidget(pix_label("bow", 340, 480, 0, fill_missing=False, missing_text="🎀"),
                      2, Qt.AlignmentFlag.AlignCenter)
        self.root.addLayout(row)
        self.root.addStretch(1)


# ----------------------------------------------------------------- 3-6. Layanan informasi
class HaircutPage(Page):
    def __init__(self):
        super().__init__()
        self.root.addLayout(self.title_row("✂", "HairCut"))
        row = QHBoxLayout()
        row.setSpacing(34)
        row.addStretch(1)
        row.addWidget(self._panel("haircut_kiri"))
        row.addWidget(self._panel("haircut_kanan"))
        row.addStretch(1)
        self.root.addLayout(row)
        self.root.addStretch(1)

    def _panel(self, stem):
        outer = card("hcOuter", ROSE, 28)
        ov = QVBoxLayout(outer)
        ov.setContentsMargins(14, 14, 14, 14)
        ov.addWidget(pix_label(stem, 400, 494, 20))
        return outer


class ColoringPage(Page):
    def __init__(self):
        super().__init__()
        self.root.addLayout(self.title_row("💧", "Coloring"))
        grid = QGridLayout()
        grid.setSpacing(24)
        descs = {
            "Retouch Akar": "Retouch Akar adalah layanan pewarnaan pada akar rambut yang mulai tumbuh untuk menyamarkan perbedaan warna, sehingga rambut kembali terlihat merata, segar, dan terawat.",
            "Warna Penuh": "Layanan pewarnaan seluruh rambut menggunakan satu pilihan warna untuk memberikan tampilan baru yang lebih merata, segar, dan menawan.",
            "Highlight": "Layanan pewarnaan dengan memberikan sentuhan warna pada beberapa bagian rambut untuk menciptakan dimensi, efek terang, dan tampilan rambut yang lebih berdimensi serta menarik.",
            "Balayage": "Teknik pewarnaan rambut dengan mengaplikasikan warna pada bagian tertentu secara bertahap. Hasilnya memberikan perpaduan warna yang terlihat alami, lembut, dan membuat rambut tampak lebih berdimensi.",
        }
        stems = {"Retouch Akar": "coloring_retouch_akar", "Warna Penuh": "coloring_full_coloring",
                 "Highlight": "coloring_highlight", "Balayage": "coloring_balayage"}
        titles = {"Warna Penuh": "Full coloring"}
        for i, (n, _, _, _) in enumerate(COLORING):
            c = card(f"col{i}", CARD, 24)
            v = QVBoxLayout(c)
            v.setContentsMargins(22, 18, 22, 22)
            v.setSpacing(10)
            v.addWidget(lbl(titles.get(n, n), 26, TEXT, serif=True))
            r = QHBoxLayout()
            r.setSpacing(16)
            r.addWidget(pix_label(stems[n], 150, 150, 16), 0, Qt.AlignmentFlag.AlignTop)
            r.addWidget(lbl(descs[n], 12, TEXT, wrap=True), 1, Qt.AlignmentFlag.AlignVCenter)
            v.addLayout(r)
            grid.addWidget(c, i // 2, i % 2)
        self.root.addLayout(grid)
        self.root.addStretch(1)


class InfoPage(Page):
    """Halaman Creambath & Manicure: gambar di kiri, deskripsi di kanan."""
    def __init__(self, icon, title, stem, text):
        super().__init__()
        self.root.addLayout(self.title_row(icon, title))
        c = card("infoCard", CARD, 28)
        h = QHBoxLayout(c)
        h.setContentsMargins(26, 26, 26, 26)
        h.setSpacing(28)
        h.addWidget(pix_label(stem, 520, 380, 20), 0, Qt.AlignmentFlag.AlignVCenter)
        h.addWidget(lbl(text, 19, TEXT, serif=True, wrap=True), 1, Qt.AlignmentFlag.AlignVCenter)
        self.root.addWidget(c)
        self.root.addStretch(1)


# ----------------------------------------------------------------- 7. Pilih layanan
class ServicesPage(Page):
    def __init__(self, app):
        super().__init__()
        self.app = app
        self.cards = []    # (checkbox, nama, harga, menit)
        self.radios = []   # (radio, nama, harga, menit)

        outer = QHBoxLayout()
        outer.setSpacing(30)

        left = QVBoxLayout()
        left.setSpacing(12)
        left.addWidget(lbl("Pilih layanan", 38, MAROON, serif=True))
        left.addWidget(lbl("Pilih layanan atau paket yang kamu inginkan.", 14))
        left.addWidget(stepper(0))
        left.addSpacing(8)
        left.addWidget(lbl("Pilih layanan", 24, TEXT, serif=True))
        left.addWidget(lbl("Durasi beberapa layanan dijumlahkan, lalu dibulatkan ke sesi 1 jam berikutnya.", 12))
        grid = QGridLayout()
        grid.setSpacing(12)
        for i, (n, d, p, m) in enumerate(SERVICES):
            grid.addWidget(self._service_card(n, d, p, m), i // 2, i % 2)
        left.addLayout(grid)
        left.addWidget(self._coloring_card())
        left.addStretch(1)
        outer.addLayout(left, 3)

        # ringkasan
        summ, sv = summary_card("sumCard", 300, "Ringkasan Layanan")
        self.s_names = add_row(sv, "Layanan")
        self.s_dur = add_row(sv, "Durasi")
        sv.addSpacing(6)
        self.s_total = total_row(sv)
        self.btn_next = button("Lanjut pilih jadwal")
        self.btn_next.clicked.connect(self.next)
        sv.addWidget(self.btn_next)
        outer.addLayout(side_column(summ, 70), 1)

        self.root.addLayout(outer)
        self.root.addStretch(1)
        self._changed()

    # kartu layanan biasa (checkbox)
    def _service_card(self, n, d, p, m):
        c = card("svc_" + slug(n), "#FBF5F1", 14, "#EADBD2")
        h = QHBoxLayout(c)
        h.setContentsMargins(14, 12, 14, 12)
        h.setSpacing(10)
        chk = QCheckBox()
        chk.setStyleSheet(CHECK_CSS)
        chk.toggled.connect(self._changed)
        h.addWidget(chk, 0, Qt.AlignmentFlag.AlignTop)
        mid = QVBoxLayout()
        mid.setSpacing(2)
        mid.addWidget(lbl(n, 14, TEXT, bold=True))
        mid.addWidget(lbl(d, 11, "#6B5560", wrap=True))
        h.addLayout(mid, 1)
        rt = QVBoxLayout()
        rt.setSpacing(2)
        rt.addWidget(lbl(rupiah(p), 12, MAROON, bold=True, align=Qt.AlignmentFlag.AlignRight))
        rt.addWidget(lbl("⏱ " + fmt_minutes(m), 11, "#6B5560", align=Qt.AlignmentFlag.AlignRight))
        h.addLayout(rt)
        self.cards.append((chk, n, p, m))
        return c

    # kartu pewarnaan (pilih satu paket)
    def _coloring_card(self):
        c = card("colorSvc", "#FBF5F1", 14, "#EADBD2")
        v = QVBoxLayout(c)
        v.setContentsMargins(14, 12, 14, 14)
        v.setSpacing(10)

        head = QHBoxLayout()
        self.col_outer = QCheckBox()
        self.col_outer.setStyleSheet(CHECK_CSS)
        self.col_outer.clicked.connect(self._outer_clicked)
        head.addWidget(self.col_outer)
        mid = QVBoxLayout()
        mid.setSpacing(2)
        mid.addWidget(lbl("Pewarnaan", 14, TEXT, bold=True))
        mid.addWidget(lbl("Pilih satu paket pewarnaan", 11, "#6B5560"))
        head.addLayout(mid, 1)
        rt = QVBoxLayout()
        rt.addWidget(lbl("Mulai Rp 250.000", 12, MAROON, bold=True, align=Qt.AlignmentFlag.AlignRight))
        rt.addWidget(lbl("⏱ 90 mnt - 3 jam", 11, "#6B5560", align=Qt.AlignmentFlag.AlignRight))
        head.addLayout(rt)
        v.addLayout(head)

        self.col_group = QButtonGroup(self)
        self.col_group.setExclusive(True)
        grid = QGridLayout()
        grid.setSpacing(10)
        for i, (n, d, p, m) in enumerate(COLORING):
            sub = card("sub_" + slug(n), CARD, 12)
            sv = QVBoxLayout(sub)
            sv.setContentsMargins(12, 10, 12, 10)
            sv.setSpacing(3)
            rb = QRadioButton(n)
            rb.setStyleSheet(
                f"QRadioButton{{font-family:{SANS}; font-size:13px; font-weight:600; color:{TEXT};}}"
                "QRadioButton::indicator{width:16px;height:16px;border:1.5px solid #9C6B7A;border-radius:9px;background:white;}"
                f"QRadioButton::indicator:checked{{background:{MAROON};}}")
            rb.toggled.connect(self._changed)
            self.col_group.addButton(rb)
            self.radios.append((rb, n, p, m))
            sv.addWidget(rb)
            sv.addWidget(lbl(d, 11, "#5E4A54", wrap=True))
            sv.addWidget(lbl(rupiah(p), 12, MAROON, bold=True))
            sv.addWidget(lbl("⏱ " + fmt_minutes(m), 10, "#5E4A54"))
            grid.addWidget(sub, i // 2, i % 2)
        v.addLayout(grid)
        return c

    def _outer_clicked(self):
        if any(rb.isChecked() for rb, *_ in self.radios):
            self._clear_radios()
        else:
            self.col_outer.setChecked(False)

    def _clear_radios(self):
        self.col_group.setExclusive(False)
        for rb, *_ in self.radios:
            rb.setChecked(False)
        self.col_group.setExclusive(True)

    def selection(self):
        return ([(n, m, p) for chk, n, p, m in self.cards if chk.isChecked()]
                + [(f"Pewarnaan - {n}", m, p) for rb, n, p, m in self.radios if rb.isChecked()])

    def _changed(self, *_):
        sel = self.selection()
        self.col_outer.blockSignals(True)
        self.col_outer.setChecked(any(rb.isChecked() for rb, *_ in self.radios))
        self.col_outer.blockSignals(False)
        self.s_names.setText(", ".join(n for n, _, _ in sel) or "-")
        self.s_dur.setText(fmt_minutes(sum(m for _, m, _ in sel)) if sel else "-")
        self.s_total.setText(rupiah(sum(p for _, _, p in sel)))
        self.btn_next.setEnabled(bool(sel))

    def clear(self):
        for chk, *_ in self.cards:
            chk.setChecked(False)
        self._clear_radios()

    def next(self):
        sel = self.selection()
        if not sel:
            return
        self.app.state["selected"] = sel
        self.app.go("schedule")


# ----------------------------------------------------------------- 8. Pilih jadwal
def hour_css(state):
    bg, bd, fg = {"free": (WHITE, "#E6D6CE", TEXT), "some": ("#FFF3D6", "#E8C98A", TEXT),
                  "full": ("#F6DCDC", "#E3B8B8", "#A04848"), "off": ("#F1E6E0", "#E6D6CE", "#BBA9B1")}[state]
    return (f"QPushButton{{background:{bg}; color:{fg}; border:1px solid {bd}; border-radius:10px;"
            f"font-family:{SANS}; font-size:11px;}}"
            f"QPushButton:checked{{background:{MAROON}; color:{BG};}}"
            f"QPushButton:disabled{{background:{bg}; color:{fg};}}")


class SchedulePage(Page):
    def __init__(self, app):
        super().__init__()
        self.app = app
        self.sel_date = None
        self.sel_hour = None
        self.sessions = 1
        self.total_min = 0
        self.dates = []

        outer = QHBoxLayout()
        outer.setSpacing(30)
        left = QVBoxLayout()
        left.setSpacing(12)
        left.addWidget(lbl("Pilih jadwal", 38, MAROON, serif=True))
        left.addWidget(lbl("Pilih tanggal dan jam mulai.", 14))
        left.addWidget(stepper(1))

        chosen = card("chosen", WHITE, 14, ROSE)
        cv = QHBoxLayout(chosen)
        cv.setContentsMargins(16, 12, 16, 12)
        cm = QVBoxLayout()
        cm.setSpacing(2)
        cm.addWidget(lbl("LAYANAN DIPILIH", 10, "#A0646E", bold=True))
        self.c_names = lbl("-", 13, TEXT, bold=True, wrap=True)
        cm.addWidget(self.c_names)
        self.c_detail = lbl("-", 11, "#6B5560")
        cm.addWidget(self.c_detail)
        cv.addLayout(cm, 1)
        edit = button("Ubah layanan", "outline", 34)
        edit.clicked.connect(lambda: self.app.go("services"))
        cv.addWidget(edit)
        left.addWidget(chosen)

        left.addWidget(lbl("Pilih tanggal", 20, TEXT, serif=True))
        self.date_row = QHBoxLayout()
        self.date_row.setSpacing(10)
        self.date_group = QButtonGroup(self)
        self.date_group.setExclusive(True)
        self.date_btns = []
        for i in range(7):
            b = QPushButton()
            b.setCheckable(True)
            b.setFixedSize(66, 66)
            b.setCursor(Qt.CursorShape.PointingHandCursor)
            b.setStyleSheet(
                f"QPushButton{{background:{WHITE}; color:{TEXT}; border:1px solid #E6D6CE; border-radius:14px;"
                f"font-family:{SANS}; font-size:13px;}}"
                f"QPushButton:checked{{background:{MAROON}; color:{BG};}}"
                f"QPushButton:disabled{{color:#BBA9B1;}}")
            b.clicked.connect(lambda _=False, idx=i: self.pick_date(idx))
            self.date_group.addButton(b)
            self.date_btns.append(b)
            self.date_row.addWidget(b)
        self.date_row.addStretch(1)
        left.addLayout(self.date_row)

        left.addWidget(lbl("Pilih jam mulai", 20, TEXT, serif=True))
        self.note = lbl("", 11, "#6B5560", wrap=True)
        left.addWidget(self.note)
        self.alert = lbl("", 12, "#B04A4A", bold=True, wrap=True)
        left.addWidget(self.alert)
        hr = QHBoxLayout()
        hr.setSpacing(8)
        self.hour_group = QButtonGroup(self)
        self.hour_group.setExclusive(True)
        self.hour_btns = {}
        for h in HOURS:
            b = QPushButton("ist." if h in BREAK_HOURS else f"{h:02d}\n0/{QUOTA}")
            b.setCheckable(True)
            b.setFixedSize(58, 52)
            b.setCursor(Qt.CursorShape.PointingHandCursor)
            b.setStyleSheet(hour_css("free"))
            b.clicked.connect(lambda _=False, hh=h: self.pick_hour(hh))
            self.hour_group.addButton(b)
            self.hour_btns[h] = b
            hr.addWidget(b)
        hr.addStretch(1)
        left.addLayout(hr)
        self.slot_text = lbl("", 14, MAROON, bold=True)
        left.addWidget(self.slot_text)
        left.addStretch(1)
        outer.addLayout(left, 3)

        summ, sv = summary_card("sumCard2", 310, "Ringkasan Layanan")
        self.s_names = add_row(sv, "Layanan")
        self.s_dur = add_row(sv, "Durasi")
        self.s_sess = add_row(sv, "Sesi yang dibutuhkan")
        self.s_date = add_row(sv, "Tanggal")
        self.s_time = add_row(sv, "Jam")
        sv.addSpacing(6)
        self.s_total = total_row(sv)
        sv.addWidget(lbl("Durasi dibulatkan ke sesi 1 jam. Kuota 3 pelanggan di setiap sesi.", 10, "#6B5560", wrap=True))
        nxt = button("Lanjut ke pembayaran")
        nxt.clicked.connect(self.next)
        sv.addWidget(nxt)
        outer.addLayout(side_column(summ, 70), 1)

        self.root.addLayout(outer)
        self.root.addStretch(1)
        self.timer = QTimer(self)                 # perbarui kuota sesi otomatis (booking dari laptop lain)
        self.timer.timeout.connect(self.live_update)
        self.timer.start(2000)

    # --- logika
    def _block_reason(self, d, h):
        """None kalau jam h bisa dipilih sebagai jam mulai; kalau tidak, alasannya."""
        if h in BREAK_HOURS:
            return "Jam istirahat"
        if d == dt.date.today() and h <= dt.datetime.now().hour:
            return "Waktu sudah lewat"
        for k in range(self.sessions):
            hh = h + k
            if hh in BREAK_HOURS or hh > 20:
                return "Layananmu butuh sesi berurutan, jamnya tidak cukup"
            if self.app.state["bookings"][(d, hh)] >= QUOTA:
                return f"Sesi {hh:02d}.00 sudah penuh"
        return None

    def _can_start(self, d, h):
        return self._block_reason(d, h) is None

    def refresh(self):
        self.app.state["bookings"] = load_bookings()      # kuota terbaru (termasuk dari laptop lain)
        sel = self.app.state["selected"]
        self.total_min = sum(m for _, m, _ in sel)
        self.sessions = max(1, math.ceil(self.total_min / 60))
        total = sum(p for _, _, p in sel)
        names = ", ".join(n for n, _, _ in sel)
        self.c_names.setText(names)
        self.c_detail.setText(f"{fmt_minutes(self.total_min)} · {self.sessions} sesi berurutan · {rupiah(total)}")
        self.s_names.setText(names)
        self.s_dur.setText(fmt_minutes(self.total_min))
        self.s_sess.setText(f"{self.sessions} sesi berurutan")
        self.s_total.setText(rupiah(total))
        self.note.setText(f"Layananmu butuh {self.sessions} sesi berurutan. Jam 12 dan 18 adalah istirahat. "
                          f"Angka di tiap jam = pelanggan yang sudah booking (maks. {QUOTA}); "
                          f"'Penuh' tidak bisa dipilih. Tampilan diperbarui otomatis.")
        self.alert.setText("")

        today = dt.date.today()
        self.dates = [today + dt.timedelta(days=i) for i in range(7)]
        self.render_dates()

        # pilih tanggal pertama yang masih tersedia
        self._uncheck_all()
        self.sel_date = None
        self.sel_hour = None
        for i, b in enumerate(self.date_btns):
            if b.isEnabled():
                b.setChecked(True)
                self.pick_date(i)
                break
        else:
            self.update_hours()
            self.update_summary()

    def render_dates(self):
        bk = self.app.state["bookings"]
        for b, d in zip(self.date_btns, self.dates):
            full_day = all(bk[(d, h)] >= QUOTA for h in HOURS if h not in BREAK_HOURS)
            b.setText(f"{DAY_ABBR[d.weekday()]}\n{d.day}" + ("\nPenuh" if full_day else ""))
            b.setEnabled(any(self._can_start(d, h) for h in HOURS))

    def live_update(self):
        """Dipanggil tiap 2 detik: baca ulang antrean.csv, perbarui tombol tanpa mereset pilihan pengguna."""
        if not self.isVisible() or not self.dates:
            return
        try:
            fresh = load_bookings()
        except Exception:
            return
        strip = lambda m: {k: v for k, v in m.items() if v}
        if strip(fresh) == strip(self.app.state["bookings"]):
            return
        self.app.state["bookings"] = fresh
        self.render_dates()
        msg = ""
        if self.sel_date is not None:
            idx = self.dates.index(self.sel_date)
            if not self.date_btns[idx].isEnabled():
                self._uncheck_all()
                msg = f"{fmt_date(self.sel_date)} baru saja penuh, silakan pilih tanggal lain."
                self.sel_date = None
                self.sel_hour = None
            elif self.sel_hour is not None and not self._can_start(self.sel_date, self.sel_hour):
                msg = f"Sesi {self.sel_hour:02d}.00 baru saja penuh, silakan pilih jam lain."
                self.sel_hour = None
        self.update_hours()
        self.update_summary()
        self.alert.setText(msg)

    def _uncheck_all(self):
        for g, btns in ((self.date_group, self.date_btns), (self.hour_group, list(self.hour_btns.values()))):
            g.setExclusive(False)
            for b in btns:
                b.setChecked(False)
            g.setExclusive(True)

    def pick_date(self, idx):
        self.sel_date = self.dates[idx]
        self.sel_hour = None
        self.alert.setText("")
        self.update_hours()
        self.update_summary()

    def pick_hour(self, h):
        self.sel_hour = h
        self.alert.setText("")
        self.update_summary()

    def update_hours(self):
        d = self.sel_date
        bk = self.app.state["bookings"]
        self.hour_group.setExclusive(False)
        for h, b in self.hour_btns.items():
            if h in BREAK_HOURS:
                b.setText("ist.")
                b.setStyleSheet(hour_css("off"))
                b.setToolTip("Jam istirahat")
                b.setEnabled(False)
                b.setChecked(False)
                continue
            if d is None:
                b.setText(f"{h:02d}\n-")
                b.setStyleSheet(hour_css("off"))
                b.setEnabled(False)
                b.setChecked(False)
                continue
            n = bk[(d, h)]
            reason = self._block_reason(d, h)
            if n >= QUOTA:
                b.setText(f"{h:02d}\nPenuh")
                state = "full"
            else:
                b.setText(f"{h:02d}\n{n}/{QUOTA}")
                state = "off" if reason else ("some" if n else "free")
            b.setStyleSheet(hour_css(state))
            b.setToolTip(reason or f"Terisi {n} dari {QUOTA} pelanggan")
            b.setEnabled(reason is None)
            b.setChecked(reason is None and h == self.sel_hour)
        self.hour_group.setExclusive(True)

    def update_summary(self):
        self.s_date.setText(fmt_date(self.sel_date) if self.sel_date else "-")
        if self.sel_date and self.sel_hour is not None:
            t = time_range(self.sel_hour, self.sessions)
            self.s_time.setText(t)
            self.slot_text.setText(f"Jadwal dipilih: {fmt_date(self.sel_date)}, {t}")
        else:
            self.s_time.setText("-")
            self.slot_text.setText("")

    def next(self):
        if not self.sel_date or self.sel_hour is None:
            QMessageBox.warning(self, "Jadwal belum dipilih", "Pilih tanggal dan jam mulai terlebih dulu.")
            return
        st = self.app.state
        st["bookings"] = load_bookings()                     # pastikan sesi belum direbut orang lain
        if not self._can_start(self.sel_date, self.sel_hour):
            QMessageBox.warning(self, "Sesi penuh", "Sesi yang kamu pilih baru saja penuh. Silakan pilih jam lain.")
            self.render_dates()
            self.sel_hour = None
            self.update_hours()
            self.update_summary()
            return
        st["date"], st["hour"], st["sessions"] = self.sel_date, self.sel_hour, self.sessions
        self.app.go("payment")


# ----------------------------------------------------------------- 9. Pembayaran
class PaymentPage(Page):
    def __init__(self, app):
        super().__init__()
        self.app = app
        self.root.addLayout(self.title_row("▦", "Pembayaran"))
        self.root.addWidget(lbl("Pindai QRIS untuk membayar janji temumu.", 14))
        self.root.addWidget(stepper(2))
        self.root.addSpacing(10)

        row = QHBoxLayout()
        row.setSpacing(40)
        row.addStretch(1)

        qr = card("qrCard", WHITE, 22, "#EADBD2")
        qr.setFixedWidth(420)
        qv = QVBoxLayout(qr)
        qv.setContentsMargins(24, 20, 24, 24)
        qv.setSpacing(10)
        qv.addWidget(lbl("BAYAR DENGAN QRIS", 11, "#A0646E", bold=True, align=Qt.AlignmentFlag.AlignHCenter))
        qv.addWidget(pix_label("qris", 240, 240, 8, missing_text="qris.png\n(taruh di assets/)"),
                     0, Qt.AlignmentFlag.AlignHCenter)
        self.amount = lbl("Rp 0", 30, MAROON, serif=True, align=Qt.AlignmentFlag.AlignHCenter)
        qv.addWidget(self.amount)
        row.addWidget(qr)

        summ, sv = summary_card("paySum", 300, "Ringkasan janji")
        self.s_date = add_row(sv, "Tanggal")
        self.s_time = add_row(sv, "Sesi")
        self.s_names = add_row(sv, "Layanan")
        sv.addSpacing(14)
        paid = button("Saya sudah bayar")
        paid.clicked.connect(self.send_payment)
        sv.addWidget(paid)
        done = button("selesai", "outline")
        done.clicked.connect(self.cancel)
        sv.addWidget(done)
        row.addLayout(side_column(summ))
        row.addStretch(1)
        self.root.addLayout(row)
        self.root.addStretch(1)

    def refresh(self):
        st = self.app.state
        total = sum(p for _, _, p in st["selected"])
        self.amount.setText(rupiah(total))
        self.s_date.setText(fmt_date(st["date"]))
        self.s_time.setText(time_range(st["hour"], st["sessions"]))
        self.s_names.setText(", ".join(n for n, _, _ in st["selected"]))

    @csv_guard
    def send_payment(self):
        """Tanpa menunggu admin: catat pembayaran, otomatis lunas + masuk antrean, lalu ke halaman berhasil."""
        st = self.app.state
        st["bookings"] = load_bookings()                   # cek ulang kuota dari file bersama
        if any(st["bookings"][(st["date"], st["hour"] + k)] >= QUOTA for k in range(st["sessions"])):
            QMessageBox.warning(self, "Sesi penuh", "Sesi yang kamu pilih baru saja penuh. Silakan pilih jadwal lain.")
            self.app.go("schedule")
            return
        u = st["user"]
        pay_id = new_pay_id()
        row = {"id": pay_id, "waktu_dibuat": now_text(), "nama": u["name"], "email": u["email"],
               "no_hp": hp_to_csv(u["phone"]), "tanggal": st["date"].isoformat(),
               "jam_mulai": f"{st['hour']:02d}:00", "jam_selesai": f"{st['hour'] + st['sessions']:02d}:00",
               "layanan": ", ".join(n for n, _, _ in st["selected"]),
               "total": sum(p for _, _, p in st["selected"]), "status": "menunggu",
               "nomor_antrean": "", "waktu_konfirmasi": "", "catatan": ""}
        if not safe_append(self, PAY_CSV, PAY_FIELDS, row):
            return
        ok, msg = approve_payment(pay_id)
        if not ok:
            QMessageBox.warning(self, "Pembayaran gagal", msg)
            self.app.go("schedule")
            return
        self.app.finish_payment(find_payment(pay_id))

    def cancel(self):
        r = QMessageBox.question(self, "Batalkan pembayaran?",
                                 "Janji belum dibayar dan tidak akan disimpan. Kembali ke beranda?")
        if r == QMessageBox.StandardButton.Yes:
            self.app.go("home")


# ----------------------------------------------------------------- 10. Pembayaran berhasil
class SuccessPage(Page):
    def __init__(self, app):
        super().__init__()
        self.app = app
        self.root.addStretch(1)
        row = QHBoxLayout()
        row.setSpacing(40)
        row.addStretch(1)

        main = card("okCard", WHITE, 22, "#EADBD2")
        main.setFixedSize(380, 400)
        mv = QVBoxLayout(main)
        mv.setContentsMargins(24, 28, 24, 24)
        mv.addWidget(lbl("Pembayaran Berhasil", 24, TEXT, serif=True, bold=True,
                         align=Qt.AlignmentFlag.AlignHCenter))
        mv.addStretch(1)
        chk = QLabel("✓")
        chk.setFixedSize(150, 150)
        chk.setAlignment(Qt.AlignmentFlag.AlignCenter)
        chk.setStyleSheet(f"background:{BG}; color:{MAROON}; border-radius:44px; font-size:80px;")
        mv.addWidget(chk, 0, Qt.AlignmentFlag.AlignHCenter)
        mv.addSpacing(10)
        mv.addWidget(lbl("NOMOR ANTREAN", 11, "#A0646E", bold=True, align=Qt.AlignmentFlag.AlignHCenter))
        self.queue = lbl("-", 34, MAROON, serif=True, align=Qt.AlignmentFlag.AlignHCenter)
        mv.addWidget(self.queue)
        mv.addStretch(1)
        row.addWidget(main)

        summ, sv = summary_card("okSum", 300, "Ringkasan janji")
        self.s_date = add_row(sv, "Tanggal")
        self.s_time = add_row(sv, "Sesi")
        self.s_names = add_row(sv, "Layanan")
        sv.addSpacing(14)
        b1 = button("Lihat profil & antrean")
        b1.clicked.connect(lambda: self.app.go("profile"))
        sv.addWidget(b1)
        b2 = button("Kembali ke beranda", "outline")
        b2.clicked.connect(lambda: self.app.go("home"))
        sv.addWidget(b2)
        row.addLayout(side_column(summ))
        row.addStretch(1)
        self.root.addLayout(row)
        self.root.addStretch(1)

    def refresh(self):
        a = self.app.state["appointment"]
        if not a:
            return
        self.queue.setText(a["queue"])
        self.s_date.setText(fmt_date(a["date"]))
        self.s_time.setText(time_range(a["hour"], a["sessions"]))
        self.s_names.setText(", ".join(a["names"]))


# ----------------------------------------------------------------- 11. Profil
class ProfilePage(Page):
    def __init__(self, app):
        super().__init__()
        self.app = app
        self.root.addLayout(self.title_row("◉", "Profil"))

        row = QHBoxLayout()
        row.addStretch(1)
        box = card("profCard", SOFT, 30, "#EADBD2")
        h = QHBoxLayout(box)
        h.setContentsMargins(16, 16, 40, 16)
        h.setSpacing(40)
        left = card("profLeft", MAROON, 28)
        left.setFixedSize(260, 260)
        lv = QVBoxLayout(left)
        lv.addWidget(logo_widget(52), 0, Qt.AlignmentFlag.AlignCenter)
        h.addWidget(left)
        form = QVBoxLayout()
        form.setSpacing(12)
        form.addStretch(1)
        self.in_name = PillInput("👤", "Nama Lengkap", True)
        self.in_email = PillInput("✉", "Email", True)
        self.in_phone = PillInput("☎", "Nomor HP", True)
        for w in (self.in_name, self.in_email, self.in_phone):
            w.setMinimumWidth(340)
            form.addWidget(w)
        out = button("Logout")
        out.clicked.connect(self.logout)
        form.addWidget(out)
        form.addStretch(1)
        h.addLayout(form)
        row.addWidget(box)
        row.addStretch(1)
        self.root.addLayout(row)

        self.appt = card("apptCard", CARD, 18)
        av = QHBoxLayout(self.appt)
        av.setContentsMargins(26, 16, 26, 16)
        am = QVBoxLayout()
        am.setSpacing(3)
        am.addWidget(lbl("JANJI AKTIF", 12, TEXT, serif=True, bold=True))
        self.a_when = lbl("Belum ada janji aktif.", 20, TEXT, serif=True, wrap=True)
        am.addWidget(self.a_when)
        self.a_svc = lbl("", 13, TEXT)
        am.addWidget(self.a_svc)
        av.addLayout(am, 1)
        aq = QVBoxLayout()
        aq.setSpacing(0)
        aq.addWidget(lbl("ANTREAN", 13, TEXT, align=Qt.AlignmentFlag.AlignRight))
        self.a_queue = lbl("-", 38, TEXT, serif=True, align=Qt.AlignmentFlag.AlignRight)
        aq.addWidget(self.a_queue)
        av.addLayout(aq)
        wrap = QHBoxLayout()
        wrap.addStretch(1)
        self.appt.setMinimumWidth(760)
        self.appt.setMaximumWidth(900)
        wrap.addWidget(self.appt)
        wrap.addStretch(1)
        self.root.addLayout(wrap)
        self.root.addStretch(1)

    def refresh(self):
        u = self.app.state["user"] or {}
        self.in_name.edit.setText(u.get("name", ""))
        self.in_email.edit.setText(u.get("email", ""))
        self.in_phone.edit.setText(u.get("phone", ""))
        st = self.app.state
        if st["user"]:
            st["appointment"] = load_appointment(st["user"]["email"])   # selalu baca terbaru dari file
        a = st["appointment"]
        if a:
            self.a_when.setText(f"{fmt_date(a['date'])} . {time_range(a['hour'], a['sessions'])} WIB")
            self.a_svc.setText(", ".join(a["names"]))
            self.a_queue.setText(a["queue"])
        else:
            self.a_when.setText("Belum ada janji aktif.")
            self.a_svc.setText("")
            self.a_queue.setText("-")

    def logout(self):
        r = QMessageBox.question(self, "Logout", "Yakin ingin keluar dari akun?")
        if r == QMessageBox.StandardButton.Yes:
            self.app.logout()


# ----------------------------------------------------------------- 12. Admin
class AdminPage(Page):
    QUEUE_COLS = [("nomor_antrean", "Antrean"), ("nama", "Nama"), ("tanggal", "Tanggal"), ("jam", "Jam"),
                  ("layanan", "Layanan"), ("total", "Total"), ("no_hp", "No. HP"), ("waktu_bayar", "Waktu bayar")]
    USER_COLS = [("waktu_login", "Waktu login"), ("nama", "Nama"), ("email", "Email"), ("no_hp", "No. HP")]
    PAY_COLS = [("id", "ID bayar"), ("waktu_dibuat", "Waktu"), ("nama", "Nama"), ("layanan", "Layanan"),
                ("total", "Total"), ("status", "Status"), ("nomor_antrean", "Antrean"), ("catatan", "Catatan")]
    TAB_NAMES = ("Antrean masuk", "Pengguna login", "Pembayaran")

    def __init__(self, app):
        super().__init__()
        self.app = app
        self.root.addLayout(self.title_row("⚙", "Admin"))
        self.root.addWidget(lbl("Semua antrean yang masuk, pengguna yang login, dan verifikasi pembayaran. "
                                "Data tersimpan sebagai CSV (bisa dibuka di Excel).", 13))
        self.path_info = lbl("", 11, "#A0646E", wrap=True)
        self.root.addWidget(self.path_info)

        stats = QHBoxLayout()
        stats.setSpacing(16)
        self.st_queue = self._stat(stats, "Total antrean")
        self.st_users = self._stat(stats, "Pengguna login")
        self.st_income = self._stat(stats, "Total pembayaran")
        self.st_pending = self._stat(stats, "Menunggu konfirmasi")
        stats.addStretch(1)
        self.root.addLayout(stats)

        bar = QHBoxLayout()
        bar.setSpacing(10)
        self.tab_btns = []
        for i, text in enumerate(self.TAB_NAMES):
            b = QPushButton(text)
            b.setCheckable(True)
            b.setCursor(Qt.CursorShape.PointingHandCursor)
            b.setStyleSheet(
                f"QPushButton{{background:{WHITE}; color:{MAROON}; border:1px solid #E6D6CE; border-radius:17px;"
                f"font-family:{SANS}; font-size:13px; padding:7px 20px;}}"
                f"QPushButton:checked{{background:{MAROON}; color:{BG};}}")
            b.clicked.connect(lambda _=False, k=i: self.show_tab(k))
            self.tab_btns.append(b)
            bar.addWidget(b)
        self.search = QLineEdit()
        self.search.setPlaceholderText("🔍 Cari nama / layanan / tanggal ...")
        self.search.setFixedHeight(36)
        self.search.setMinimumWidth(320)
        self.search.setStyleSheet(f"background:white; border:1px solid #E6D6CE; border-radius:18px; padding:0 14px;"
                                  f"font-family:{SANS}; font-size:13px; color:{TEXT};")
        self.search.textChanged.connect(self.apply_filter)
        bar.addWidget(self.search)
        bar.addStretch(1)
        bar2 = QHBoxLayout()
        bar2.setSpacing(10)
        bar2.addStretch(1)
        for text, fn, kind in (("Konfirmasi pembayaran", self.approve, "primary"), ("Tolak", self.reject, "outline"),
                               ("Refresh", self.refresh, "outline"), ("Buka CSV", self.open_excel, "outline"),
                               ("Ekspor Excel (.xlsx)", self.export_excel, "outline"),
                               ("Ubah folder data", self.change_folder, "outline"),
                               ("Keluar admin", self.app.logout, "outline")):
            b = button(text, kind, 36)
            b.clicked.connect(fn)
            bar2.addWidget(b)
        self.root.addLayout(bar)
        self.root.addLayout(bar2)

        self.queue_table = self._table(self.QUEUE_COLS)
        self.user_table = self._table(self.USER_COLS)
        self.stack = QStackedWidget()
        self.stack.addWidget(self.queue_table)
        self.stack.addWidget(self.user_table)
        self.pay_table = self._table(self.PAY_COLS)
        self.stack.addWidget(self.pay_table)
        self.stack.setMinimumHeight(380)
        self.root.addWidget(self.stack, 1)
        self.show_tab(0)
        self.timer = QTimer(self)                 # segarkan otomatis tiap 3 detik (antrean dari laptop lain)
        self.timer.timeout.connect(lambda: self.refresh() if self.isVisible() else None)
        self.timer.start(3000)

    def change_folder(self):
        d = QFileDialog.getExistingDirectory(self, "Pilih folder data (samakan di semua laptop)", str(DATA_DIR))
        if not d:
            return
        try:
            set_data_dir(d)
            DATA_DIR.mkdir(parents=True, exist_ok=True)
        except OSError as e:
            QMessageBox.warning(self, "Folder tidak bisa dipakai", f"Tidak bisa menulis ke folder tersebut:\n{e}")
            return
        self.app.state["bookings"] = load_bookings()
        self.refresh()

    def _stat(self, layout, caption):
        c = card("stat_" + slug(caption), WHITE, 18, "#EADBD2")
        c.setFixedSize(220, 84)
        v = QVBoxLayout(c)
        v.setContentsMargins(18, 10, 18, 10)
        v.setSpacing(0)
        value = lbl("0", 26, MAROON, serif=True)
        v.addWidget(value)
        v.addWidget(lbl(caption, 11, "#6B5560"))
        layout.addWidget(c)
        return value

    def _table(self, cols):
        t = QTableWidget(0, len(cols))
        t.setHorizontalHeaderLabels([c[1] for c in cols])
        t.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        t.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        t.setAlternatingRowColors(True)
        t.verticalHeader().setVisible(False)
        t.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.ResizeToContents)
        t.horizontalHeader().setStretchLastSection(True)
        t.setStyleSheet(
            f"QTableWidget{{background:{WHITE}; alternate-background-color:#FBF5F1; border:1px solid #EADBD2;"
            f"gridline-color:#F0E4DE; font-family:{SANS}; font-size:12px; color:{TEXT};}}"
            f"QHeaderView::section{{background:{MAROON}; color:{BG}; padding:8px; border:none;"
            f"font-family:{SANS}; font-size:12px;}}"
            f"QTableWidget::item{{padding:6px 12px;}}"
            f"QTableWidget::item:selected{{background:#EFDDD5; color:{TEXT};}}")
        return t

    def show_tab(self, i):
        self.stack.setCurrentIndex(i)
        for k, b in enumerate(self.tab_btns):
            b.setChecked(k == i)
        self.apply_filter()

    def _fill(self, table, cols, rows):
        table.setRowCount(len(rows))
        for r, row in enumerate(rows):
            for c, (key, _) in enumerate(cols):
                table.setItem(r, c, QTableWidgetItem(row.get(key, "")))

    def _selected_pay_id(self):
        if self.stack.currentIndex() != 2:
            self.show_tab(2)
            QMessageBox.information(self, "Pilih pembayaran", "Pilih dulu satu baris di tab Pembayaran.")
            return None
        r = self.pay_table.currentRow()
        if r < 0 or self.pay_table.item(r, 0) is None:
            QMessageBox.information(self, "Pilih pembayaran", "Klik satu baris pembayaran yang statusnya 'menunggu'.")
            return None
        return self.pay_table.item(r, 0).text()

    @csv_guard
    def approve(self):
        pid = self._selected_pay_id()
        if not pid:
            return
        r = QMessageBox.question(self, "Konfirmasi pembayaran",
                                 f"Pastikan uang {pid} sudah benar-benar masuk.\nTandai LUNAS dan terbitkan nomor antrean?")
        if r != QMessageBox.StandardButton.Yes:
            return
        ok, msg = approve_payment(pid)
        (QMessageBox.information if ok else QMessageBox.warning)(self, "Konfirmasi pembayaran", msg)
        self.refresh()

    @csv_guard
    def reject(self):
        pid = self._selected_pay_id()
        if not pid:
            return
        row = update_payment(pid, only_if="menunggu", status="ditolak", waktu_konfirmasi=now_text(),
                             catatan="Pembayaran tidak ditemukan / ditolak admin")
        if row is None:
            QMessageBox.information(self, "Tidak bisa ditolak", "Hanya pembayaran berstatus 'menunggu' yang bisa ditolak.")
        self.refresh()

    def refresh(self):
        queue = read_csv(QUEUE_CSV)
        users = read_csv(USERS_CSV)
        pays = read_csv(PAY_CSV)
        keep = None
        if self.pay_table.currentRow() >= 0 and self.pay_table.item(self.pay_table.currentRow(), 0):
            keep = self.pay_table.item(self.pay_table.currentRow(), 0).text()
        order = {"menunggu": 0}
        p_rows = [{**r, "total": rupiah(int(r.get("total") or 0)), "no_hp": hp_from_csv(r.get("no_hp"))}
                  for r in sorted(reversed(pays), key=lambda r: order.get(r.get("status"), 1))]
        pending = sum(1 for r in pays if r.get("status") == "menunggu")
        self._fill(self.pay_table, self.PAY_COLS, p_rows)
        if keep:
            for i, r in enumerate(p_rows):
                if r["id"] == keep:
                    self.pay_table.selectRow(i)
                    break
        self.st_pending.setText(str(pending))
        self.tab_btns[2].setText(f"Pembayaran ({pending})" if pending else "Pembayaran")
        income = 0
        q_rows = []
        for r in reversed(queue):                      # terbaru di atas
            total = int(r.get("total") or 0)
            income += total
            q_rows.append({**r, "jam": f"{r['jam_mulai']} - {r['jam_selesai']}", "total": rupiah(total),
                           "no_hp": hp_from_csv(r.get("no_hp"))})
        u_rows = [{**r, "no_hp": hp_from_csv(r.get("no_hp"))} for r in reversed(users)]
        self._fill(self.queue_table, self.QUEUE_COLS, q_rows)
        self._fill(self.user_table, self.USER_COLS, u_rows)
        def info(p):
            return f"{p.name}: {len(read_csv(p))} baris" if p.exists() else f"{p.name}: belum ada"
        self.path_info.setText(f"Membaca data dari: {DATA_DIR}   |   {info(QUEUE_CSV)}   |   "
                               f"{info(USERS_CSV)}   |   {info(PAY_CSV)}")
        self.st_queue.setText(str(len(queue)))
        self.st_users.setText(str(len(users)))
        self.st_income.setText(rupiah(income))
        self.apply_filter()

    def apply_filter(self, *_):
        text = self.search.text().strip().lower()
        for table in (self.queue_table, self.user_table, self.pay_table):
            for r in range(table.rowCount()):
                hit = not text or any(text in (table.item(r, c).text().lower())
                                      for c in range(table.columnCount()))
                table.setRowHidden(r, not hit)

    def open_excel(self):
        path = (QUEUE_CSV, USERS_CSV, PAY_CSV)[self.stack.currentIndex()]
        if not path.exists():
            QMessageBox.information(self, "Belum ada data", f"{path.name} belum dibuat karena belum ada data.")
            return
        # buka SALINAN supaya Excel tidak mengunci file asli (kalau terkunci, pelanggan gagal menyimpan data)
        copy = Path(tempfile.gettempdir()) / f"salinan_{path.name}"
        try:
            shutil.copyfile(path, copy)
        except OSError:
            copy = path
        QDesktopServices.openUrl(QUrl.fromLocalFile(str(copy)))

    def export_excel(self):
        if not (QUEUE_CSV.exists() or USERS_CSV.exists() or PAY_CSV.exists()):
            QMessageBox.information(self, "Belum ada data", "Belum ada data untuk diekspor.")
            return
        try:
            path = export_xlsx()
        except ImportError:
            QMessageBox.information(self, "Perlu openpyxl",
                                    "Untuk ekspor .xlsx, install dulu di terminal:\n\npython -m pip install openpyxl")
            return
        except PermissionError:
            QMessageBox.warning(self, "File sedang dibuka", "Tutup laporan_lumea.xlsx di Excel terlebih dahulu.")
            return
        QDesktopServices.openUrl(QUrl.fromLocalFile(str(path)))

# ----------------------------------------------------------------- jendela utama
class LumeaApp(QMainWindow):
    FOOTER_PAGES = {"register", "home", "services", "schedule", "payment", "success", "profile"}

    def __init__(self):
        super().__init__()
        self.setWindowTitle("LUMEA Beauty & Hair Studio Salon")
        self.resize(1280, 800)
        self.setMinimumSize(1000, 680)
        self.state = self._new_state()

        central = QWidget()
        central.setStyleSheet(f"background:{BG};")
        v = QVBoxLayout(central)
        v.setContentsMargins(0, 0, 0, 0)
        v.setSpacing(0)
        self.navbar = Navbar()
        self.navbar.go.connect(self.go)
        self.stack = QStackedWidget()
        self.footer = Footer()
        v.addWidget(self.navbar)
        v.addWidget(self.stack, 1)
        v.addWidget(self.footer)
        self.setCentralWidget(central)

        self.pages = {
            "register": RegisterPage(self),
            "home": HomePage(self),
            "haircut": HaircutPage(),
            "coloring": ColoringPage(),
            "creambath": InfoPage(
                "❀", "Creambath", "creambath",
                "Luxury Creambath merupakan perawatan rambut premium yang memberikan pengalaman relaksasi "
                "sekaligus perawatan menyeluruh. Perawatan ini meliputi creambath dengan krim pilihan, pijat "
                "kepala dan bahu, steaming, penggunaan hair vitamin dan hair tonic, serta blow dry. Cocok untuk "
                "kamu yang ingin memanjakan diri sekaligus menjaga rambut agar tetap lembut, sehat, dan terawat."),
            "manicure": InfoPage(
                "✦", "Manicure", "manicure",
                "Luxury Manicure merupakan perawatan kuku tangan premium yang memberikan pengalaman relaksasi "
                "sekaligus perawatan menyeluruh. Perawatan ini meliputi pembersihan kuku, pemotongan dan "
                "pembentukan kuku, perawatan kutikula, eksfoliasi, pijat lembut pada tangan, serta aplikasi nail "
                "polish pilihan. Cocok untuk kamu yang ingin mempercantik tampilan kuku sekaligus menjaga tangan "
                "agar tetap bersih, lembut, dan terawat."),
            "services": ServicesPage(self),
            "schedule": SchedulePage(self),
            "payment": PaymentPage(self),
            "success": SuccessPage(self),
            "profile": ProfilePage(self),
            "admin": AdminPage(self),
        }
        self.scrolls = {}
        for name, page in self.pages.items():
            sa = scrollable(page)
            self.scrolls[name] = sa
            self.stack.addWidget(sa)
        saved = load_session()                       # buka lagi aplikasi -> langsung masuk dengan akun terakhir
        if saved:
            self.state["user"] = saved
            self.state["appointment"] = load_appointment(saved["email"])
            self.go("home")
        else:
            self.go("register")

    @staticmethod
    def _new_state():
        return {"user": None, "is_admin": False, "selected": [], "date": None, "hour": None, "sessions": 1,
                "appointment": None, "bookings": load_bookings()}

    def go(self, name):
        # admin butuh login admin; halaman lain (selain registrasi) butuh akun
        if name == "admin":
            if not self.state["is_admin"]:
                name = "register"
        elif not self.state["user"] and name != "register":
            name = "register"
        # halaman jadwal/pembayaran butuh layanan terpilih
        if name in ("schedule", "payment") and not self.state["selected"]:
            name = "services"
        # halaman nomor antrean hanya boleh dibuka setelah pembayaran lunas
        if name == "success" and not self.state["appointment"]:
            name = "home"
        page = self.pages[name]
        if hasattr(page, "refresh"):
            page.refresh()
        self.stack.setCurrentWidget(self.scrolls[name])
        self.navbar.set_links_visible(name not in ("register", "admin"))
        self.navbar.highlight(name)
        self.footer.setVisible(name in self.FOOTER_PAGES)

    def finish_payment(self, row):
        """Dipanggil setelah pembayaran tercatat lunas -> tampilkan nomor antrean."""
        st = self.state
        st["appointment"] = appt_from_row(row)
        st["bookings"] = load_bookings()
        st["selected"] = []
        self.pages["services"].clear()
        self.go("success")

    def logout(self):
        clear_session()
        self.state = self._new_state()
        self.pages["services"].clear()
        self.pages["register"].clear()
        self.go("register")


if __name__ == "__main__":
    app = QApplication(sys.argv)
    app.setStyle("Fusion")
    win = LumeaApp()
    win.show()
    sys.exit(app.exec())
