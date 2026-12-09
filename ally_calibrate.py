#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ally_calibrate.py - stickcalibratie voor de ASUS ROG Ally (Z1 / Z1 Extreme)
onder SteamOS (Arch / Holo) en andere Linux-distributies.

Dit is GEEN BIOS-instelling: de calibratie zit in de firmware van de
controller-MCU van de Ally. Het script praat daar via hidraw rechtstreeks mee,
met dezelfde HID-opdrachten die ook in de Linux-driver hid-asus-ally
(Luke D. Jones) staan. De waarden worden in de controller zelf bewaard,
dus ook na een herstart en onder Windows.

Gebruik (Desktop Mode > Konsole):
    sudo python3 ally_calibrate.py            # opent de GUI in de browser
    sudo python3 ally_calibrate.py status     # of werk op de opdrachtregel:
    sudo python3 ally_calibrate.py calibrate
    sudo python3 ally_calibrate.py live
    sudo python3 ally_calibrate.py restore BESTAND
    sudo python3 ally_calibrate.py reset

De GUI is lokaal bereikbaar via http://127.0.0.1:8765/ zonder URL-token.
Kies desgewenst een andere poort met gui --port. Gebruik touchscreen, muis of
toetsenbord: het script houdt de gamepad-input exclusief vast tot het stopt.
De GUI stopt InputPlumber tijdelijk als die service actief is. Gebruik een
fysiek toetsenbord: de ingebouwde muisbediening kan tijdelijk wegvallen.
Er zijn geen externe Python-pakketten nodig.
"""

import argparse
from contextlib import contextmanager
import datetime
import errno
import fcntl
import glob
import json
import os
import pwd
import re
import select
import shutil
import struct
import subprocess
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlsplit

# --------------------------------------------------------------------------
# Constanten (afkomstig uit de hid-asus-ally kernel-driver)
# --------------------------------------------------------------------------
ASUS_VID = 0x0B05
PID_ALLY = 0x1ABE      # ROG Ally (Z1 / Z1 Extreme) - Xbox360/xpad-gamepad
PID_ALLY_X = 0x1B4C    # ROG Ally X - DInput-gamepad
PID_NAMES = {PID_ALLY: "ROG Ally (Z1 / Z1 Extreme)", PID_ALLY_X: "ROG Ally X"}

REPORT_SET = 0x5A      # report-ID voor SET_FEATURE
REPORT_GET = 0x0D      # report-ID voor GET_FEATURE
CODE_PAGE = 0xD1
REPORT_SIZE = 64
CMD_CHECK_READY = 0x0A
CMD_CALIBRATION = 0x0D
INIT_STRING = b"\x41\x53\x55\x53\x20\x54\x65\x63\x68\x2e\x49\x6e\x63\x2e\x00"  # "ASUS Tech.Inc."

AXIS_ID = {"left": 0x01, "right": 0x02, "trig_left": 0x03, "trig_right": 0x04}
STICK_FIELDS = ("y_stable", "y_min", "y_max", "x_stable", "x_min", "x_max")
SWAPPED_FIELDS = ("x_stable", "x_min", "x_max", "y_stable", "y_min", "y_max")
TRIG_FIELDS = ("stable", "max")

# evdev
EV_ABS = 3
ABS_X, ABS_Y, ABS_RX, ABS_RY = 0, 1, 3, 4
EVENT_FMT = "llHHi"
EVENT_SIZE = struct.calcsize(EVENT_FMT)
INVERT_Y = True        # xpad geeft Y omgekeerd t.o.v. de MCU (omhoog = negatief)

# Calibratie-instellingen
REST_SECS = 1.5        # meetduur stick-in-rust
SETTLE_SECS = 0.4      # wachttijd na schrijven
CENTER_TOL = 0.001     # maximaal 0,1% gemiddelde rustafwijking per as
REST_SPREAD = 0.01     # maximaal 1% spreiding tijdens de rustmeting
MIN_SWEEP = 0.30      # verwerp een onvolledige meting
MAX_ITERS = 10
REST_ATTEMPTS = 3
SWEEP_SECS = 8
SATURATED = 0.995      # >= 99,5% = stick haalt al volledig bereik
RANGE_MARGIN = 0.985   # zorgt dat de stick net 100% haalt
MAX_STEP = 0.20        # max. wijziging per stap = 20% van het bereik
MAX_TOTAL_CHANGE = 0.25

# Back-ups
BACKUP_RE = re.compile(r"^ally-cal-([A-Za-z0-9_-]+)-(\d{8})-(\d{6})\.json$")
TAG_LABELS = {
    "origineel": "Origineel (eerste start)",
    "voor-calibratie": "Voor de calibratie",
    "voor-restore": "Voor het terugzetten",
    "voor-reset": "Voor de fabrieksreset",
    "voor-set": "Voor een handmatige wijziging",
    "handmatig": "Handmatige back-up",
}


class DeviceError(RuntimeError):
    """Apparaat niet gevonden / niet bereikbaar."""


class CalibrationCancelled(Exception):
    """De gebruiker heeft de calibratie geannuleerd."""


class Busy(RuntimeError):
    """Er loopt al een calibratie."""


# --------------------------------------------------------------------------
# ioctl-hulpjes
# --------------------------------------------------------------------------
def _ioc(direction, typ, nr, size):
    return (direction << 30) | (size << 16) | (ord(typ) << 8) | nr


def HIDIOCSFEATURE(n):
    return _ioc(3, "H", 0x06, n)


def HIDIOCGFEATURE(n):
    return _ioc(3, "H", 0x07, n)


def EVIOCGABS(a):
    return _ioc(2, "E", 0x40 + a, 24)


EVIOCGRAB = _ioc(1, "E", 0x90, 4)


# --------------------------------------------------------------------------
# Controller-MCU via hidraw
# --------------------------------------------------------------------------
class AllyMCU:
    def __init__(self, path, pid=PID_ALLY, swap_xy=False):
        self.path = path
        self.pid = pid
        self.fd = os.open(path, os.O_RDWR)
        self.order = SWAPPED_FIELDS if swap_xy else STICK_FIELDS

    def close(self):
        try:
            os.close(self.fd)
        except OSError:
            pass

    # -- laag niveau ------------------------------------------------------
    def _set(self, payload, pad=True):
        buf = bytes(payload)
        if pad:
            buf = buf.ljust(REPORT_SIZE, b"\x00")
        fcntl.ioctl(self.fd, HIDIOCSFEATURE(len(buf)), buf)

    def _get(self):
        buf = bytearray(REPORT_SIZE)
        buf[0] = REPORT_GET
        fcntl.ioctl(self.fd, HIDIOCGFEATURE(REPORT_SIZE), buf, True)
        return bytes(buf)

    def handshake(self):
        """De 'ASUS Tech.Inc.'-begroeting die de driver bij het starten stuurt."""
        for rid in (0x0D, 0x5D, 0x5E):
            try:
                self._set(bytes([rid]) + INIT_STRING, pad=False)
            except OSError:
                pass

    def check_ready(self, tries=6):
        for _ in range(tries):
            try:
                self._set(bytes([REPORT_SET, CODE_PAGE, CMD_CHECK_READY, 0x01]))
                if self._get()[2] == CMD_CHECK_READY:
                    return True
            except OSError:
                pass
            time.sleep(0.01)
        return False

    # -- calibratie lezen -------------------------------------------------
    def _read_block(self, kind):
        """kind 1 = sticks, kind 2 = triggers."""
        self.check_ready()
        for _ in range(3):
            self._set(bytes([REPORT_SET, 0xD0, 0x03, kind, 0x20]))
            time.sleep(0.01)
            resp = self._get()
            if resp[5] == 1:
                return resp
            time.sleep(0.05)
        raise RuntimeError("De controller gaf geen geldig calibratie-antwoord.")

    def read_calibration(self):
        resp = self._read_block(1)
        v = struct.unpack(">12H", resp[6:30])
        cal = {"left": dict(zip(self.order, v[:6])),
               "right": dict(zip(self.order, v[6:]))}
        resp = self._read_block(2)
        t = struct.unpack(">4H", resp[6:14])
        cal["trig_left"] = dict(zip(TRIG_FIELDS, t[:2]))
        cal["trig_right"] = dict(zip(TRIG_FIELDS, t[2:]))
        return cal

    # -- calibratie schrijven ---------------------------------------------
    def _write_axis(self, axis, values):
        for val in values:
            if not 0 <= val <= 0xFFFF:
                raise ValueError("Waarde buiten 0..65535: %r" % (val,))
        data = b"".join(struct.pack(">H", val) for val in values)
        checksum = sum(data) & 0xFF
        pkt = bytes([REPORT_SET, CODE_PAGE, CMD_CALIBRATION, 2 + len(data),
                     0x01, axis]) + data + bytes([checksum])
        if not self.check_ready():
            raise RuntimeError("Controller niet 'ready'.")
        self._set(pkt)
        time.sleep(0.02)
        # sub-commando 3 = toepassen
        self._set(bytes([REPORT_SET, CODE_PAGE, CMD_CALIBRATION, 0x01, 0x03]))
        time.sleep(0.02)

    def write_stick(self, side, vals):
        self._write_axis(AXIS_ID[side], [int(vals[f]) for f in self.order])

    def write_trigger(self, side, vals):
        self._write_axis(AXIS_ID[side], [int(vals[f]) for f in TRIG_FIELDS])

    def write_all(self, cal):
        for side in ("left", "right"):
            self.write_stick(side, cal[side])
        for side in ("trig_left", "trig_right"):
            self.write_trigger(side, cal[side])

    def reset_axis(self, name):
        """Fabriekswaarde schrijven (sub 2) en toepassen (sub 3)."""
        if not self.check_ready():
            raise RuntimeError("Controller niet 'ready'.")
        for sub in (0x02, 0x03):
            self._set(bytes([REPORT_SET, CODE_PAGE, CMD_CALIBRATION, 0x01,
                             sub, AXIS_ID[name]]))
            time.sleep(0.02)


def hid_ids(hidraw_path):
    """(vid, pid) van /dev/hidrawN via sysfs."""
    name = os.path.basename(hidraw_path)
    try:
        with open("/sys/class/hidraw/%s/device/uevent" % name) as fh:
            m = re.search(r"HID_ID=([0-9A-Fa-f]+):([0-9A-Fa-f]+):([0-9A-Fa-f]+)", fh.read())
    except OSError:
        return (0, 0)
    return (int(m.group(2), 16), int(m.group(3), 16)) if m else (0, 0)


def find_hidraw_candidates():
    """hidraw-nodes van de Ally waarvan de descriptor report-ID 0x5A bevat."""
    found = []
    for p in sorted(glob.glob("/sys/class/hidraw/hidraw*")):
        try:
            with open(p + "/device/uevent") as fh:
                m = re.search(r"HID_ID=([0-9A-Fa-f]+):([0-9A-Fa-f]+):([0-9A-Fa-f]+)", fh.read())
            if not m:
                continue
            vid, pid = int(m.group(2), 16), int(m.group(3), 16)
            if vid != ASUS_VID or pid not in PID_NAMES:
                continue
            with open(p + "/device/report_descriptor", "rb") as fh:
                desc = fh.read()
            if b"\x85\x5a" not in desc:
                continue
            found.append((0 if b"\x85\x0d" in desc else 1,
                          "/dev/" + os.path.basename(p), pid))
        except OSError:
            continue
    return [(path, pid) for _, path, pid in sorted(found)]


def connect_mcu(hidraw=None, swap_xy=False):
    if hidraw:
        cands = [(hidraw, hid_ids(hidraw)[1] or PID_ALLY)]
    else:
        cands = find_hidraw_candidates()
    if not cands:
        raise DeviceError(
            "Geen ROG Ally-controller (0b05:1abe) gevonden via hidraw. "
            "Controleer met 'lsusb' of je een Z1/Z1 Extreme-Ally hebt, "
            "of geef zelf een apparaat op met --hidraw /dev/hidrawN.")
    for path, pid in cands:
        try:
            mcu = AllyMCU(path, pid, swap_xy)
        except PermissionError:
            raise DeviceError("Geen toegang tot %s. Start het script met sudo." % path)
        except OSError:
            continue
        mcu.handshake()
        if mcu.check_ready():
            return mcu
        mcu.close()
    raise DeviceError("De Ally-configuratie-interface antwoordt niet. "
                      "Tip: herstart de handheld of geef --hidraw /dev/hidrawN op.")


# --------------------------------------------------------------------------
# Gamepad (evdev) lezen - zonder externe bibliotheken
# --------------------------------------------------------------------------
def find_gamepads():
    found = []
    try:
        with open("/proc/bus/input/devices") as fh:
            blocks = fh.read().strip().split("\n\n")
    except OSError:
        return []
    for b in blocks:
        name = re.search(r'N: Name="(.*)"', b)
        hand = re.search(r"H: Handlers=.*?event(\d+)", b)
        ident = re.search(r"Vendor=([0-9a-fA-F]+) Product=([0-9a-fA-F]+)", b)
        absl = re.search(r"B: ABS=(.*)", b)
        if not (name and hand and ident and absl):
            continue
        vid = int(ident.group(1), 16)
        words = absl.group(1).split()
        bits = 0
        for i, w in enumerate(reversed(words)):
            bits |= int(w, 16) << (64 * i)
        if bits & 0x3F != 0x3F:        # X, Y, Z, RX, RY, RZ
            continue
        if vid == 0x28DE or re.search(r"steam|virtual|motion|sensor", name.group(1), re.I):
            continue                    # Valve-virtuele pads overslaan
        prio = 0 if vid in (0x045E, ASUS_VID) else 1
        found.append((prio, "/dev/input/event" + hand.group(1), name.group(1)))
    return [(p, n) for _, p, n in sorted(found)]


class Pad:
    SIDES = {"left": (ABS_X, ABS_Y), "right": (ABS_RX, ABS_RY)}

    def __init__(self, path):
        self.path = path
        self.fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
        self.rng, self.val = {}, {}
        self.bg = False          # True: een achtergrondthread leest de events
        self.lost = False
        self._stop = False
        self._thread = None
        self.exclusive = False
        try:
            # Keep the grab on this descriptor for the whole session.
            fcntl.ioctl(self.fd, EVIOCGRAB, 1)
            self.exclusive = True
            for code in (ABS_X, ABS_Y, ABS_RX, ABS_RY):
                buf = bytearray(24)
                fcntl.ioctl(self.fd, EVIOCGABS(code), buf, True)
                value, mn, mx = struct.unpack("3i", bytes(buf[:12]))
                if mx <= mn:
                    raise DeviceError("Ongeldig asbereik op %s." % path)
                self.rng[code], self.val[code] = (mn, mx), value
        except BaseException:
            self.close()
            raise

    def pump(self, timeout=0.01):
        select.select([self.fd], [], [], timeout)
        while not self._stop:
            try:
                data = os.read(self.fd, EVENT_SIZE * 64)
            except BlockingIOError:
                break
            except OSError as exc:
                if exc.errno == errno.ENODEV:
                    self.lost = True
                    raise DeviceError("De gamepad is verdwenen (losgekoppeld of door Steam overgenomen).")
                raise
            if not data:
                break
            for off in range(0, len(data) - EVENT_SIZE + 1, EVENT_SIZE):
                _s, _u, typ, code, value = struct.unpack_from(EVENT_FMT, data, off)
                if typ == EV_ABS and code in self.val:
                    self.val[code] = value

    def start_background(self):
        """Lees continu in een thread (nodig voor de GUI)."""
        self.bg = True

        def loop():
            try:
                while not self._stop:
                    self.pump(0.02)
            except (DeviceError, OSError, ValueError):
                self.lost = True
            finally:
                if self.lost:
                    self._release()
        self._thread = threading.Thread(target=loop, daemon=True)
        self._thread.start()

    def _release(self):
        fd, self.fd = self.fd, None
        if fd is None:
            return
        try:
            if self.exclusive:
                fcntl.ioctl(fd, EVIOCGRAB, 0)
        except OSError:
            pass  # Closing the descriptor also releases the kernel grab.
        finally:
            self.exclusive = False
            os.close(fd)

    def close(self):
        self._stop = True
        if self._thread and self._thread.is_alive():
            self._thread.join()
        self._release()

    def _wait(self, timeout):
        if self.bg:
            time.sleep(timeout)
        else:
            self.pump(timeout)
        if self.lost or not self.exclusive:
            raise DeviceError("De exclusieve verbinding met de gamepad is weggevallen.")

    def _norm(self, code):
        mn, mx = self.rng[code]
        v = self.val[code]
        if mn < 0 < mx and abs(mn + mx) <= 1:
            return v / (mx if v >= 0 else -mn)
        return (v - (mn + mx) / 2.0) / ((mx - mn) / 2.0)

    def u(self, side):
        """Stickpositie in MCU-oriëntatie (-1..1): omhoog/rechts = positief."""
        cx, cy = self.SIDES[side]
        ey = self._norm(cy)
        return self._norm(cx), (-ey if INVERT_Y else ey)

    def measure_rest(self, seconds, side=None, check=lambda: None):
        """Gemiddelde positie bij losgelaten sticks + grootste gemeten spreiding."""
        if not self.bg:
            self.pump(0.0)
        sides = (side,) if side is not None else tuple(self.SIDES)
        acc = {s: [0.0, 0.0] for s in sides}
        lo = {s: [9.0, 9.0] for s in sides}
        hi = {s: [-9.0, -9.0] for s in sides}
        n, end = 0, time.monotonic() + seconds
        while True:                      # minstens één meting
            check()
            self._wait(0.01)
            for s in sides:
                for k, v in enumerate(self.u(s)):
                    acc[s][k] += v
                    lo[s][k], hi[s][k] = min(lo[s][k], v), max(hi[s][k], v)
            n += 1
            if time.monotonic() >= end:
                break
        mean = {s: (acc[s][0] / n, acc[s][1] / n) for s in sides}
        spread = max(hi[s][k] - lo[s][k] for s in sides for k in (0, 1))
        return mean, spread

    def sweep(self, seconds, label="", on_tick=None):
        """Houd de uiterste standen per richting bij terwijl de gebruiker draait."""
        ext = {s: {"x+": 0.0, "x-": 0.0, "y+": 0.0, "y-": 0.0} for s in self.SIDES}
        end = time.time() + seconds
        while True:
            left = end - time.time()
            if left <= 0:
                break
            self._wait(0.01)
            for s in self.SIDES:
                ux, uy = self.u(s)
                e = ext[s]
                e["x+"], e["x-"] = max(e["x+"], ux), min(e["x-"], ux)
                e["y+"], e["y-"] = max(e["y+"], uy), min(e["y-"], uy)
            if on_tick:
                on_tick(label, ext, left)
        return ext


def _is_ally_gamepad(path):
    """Match the input ID or a physical USB ancestor, not the Xbox display name."""
    node = os.path.realpath("/sys/class/input/" + os.path.basename(path) + "/device")
    try:
        with open(os.path.join(node, "id/vendor")) as vendor, \
             open(os.path.join(node, "id/product")) as product:
            if int(vendor.read(), 16) == ASUS_VID and int(product.read(), 16) in PID_NAMES:
                return True
    except (OSError, ValueError):
        pass
    while node != "/":
        try:
            with open(os.path.join(node, "idVendor")) as vendor, \
                 open(os.path.join(node, "idProduct")) as product:
                return int(vendor.read(), 16) == ASUS_VID and int(product.read(), 16) in PID_NAMES
        except (OSError, ValueError):
            node = os.path.dirname(node)
    return False


def connect_pad(path=None):
    pads = dict(find_gamepads())
    if path is not None:
        if not isinstance(path, str) or path not in pads:
            raise DeviceError("Kies een gedetecteerde gamepad via --input /dev/input/eventN.")
    else:
        matches = [p for p in pads if _is_ally_gamepad(p)]
        if len(matches) != 1:
            choices = ", ".join("%s (%s)" % item for item in pads.items()) or "geen"
            raise DeviceError("Geen eenduidige ingebouwde Ally-gamepad gevonden. "
                              "Kies de juiste gamepad met --input /dev/input/eventN. "
                              "Gedetecteerd: %s." % choices)
        path = matches[0]
    try:
        return Pad(path)
    except OSError as exc:
        if exc.errno == errno.EBUSY:
            raise DeviceError(GRAB_HINT) from exc
        raise DeviceError("Gamepad %s exclusief openen mislukt: %s" % (path, exc)) from exc


# --------------------------------------------------------------------------
# Back-ups
# --------------------------------------------------------------------------
def invoking_user():
    return os.environ.get("SUDO_USER")


def _chown_to_user(path):
    user = invoking_user()
    if user:
        try:
            pw = pwd.getpwnam(user)
            os.chown(path, pw.pw_uid, pw.pw_gid)
        except (KeyError, OSError):
            pass


def data_dir():
    user = invoking_user()
    home = os.path.expanduser("~" + user) if user else os.path.expanduser("~")
    d = os.path.join(home, ".local", "share", "ally-calibrate")
    os.makedirs(d, exist_ok=True)
    _chown_to_user(d)
    return d


def save_backup(cal, tag):
    stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    path = os.path.join(data_dir(), "ally-cal-%s-%s.json" % (tag, stamp))
    n = 1
    while os.path.exists(path):          # twee back-ups in dezelfde seconde
        n += 1
        path = os.path.join(data_dir(), "ally-cal-%s-%s-%d.json" % (tag, stamp, n))
    with open(path, "w") as fh:
        json.dump(cal, fh, indent=2)
    _chown_to_user(path)
    return path


def _u16(v):
    if isinstance(v, bool) or not isinstance(v, int) or not 0 <= v <= 0xFFFF:
        raise ValueError("Ongeldige waarde in back-up: %r" % (v,))
    return v


def validate_cal(cal):
    """Controleert de structuur van een calibratie en geeft een schone kopie."""
    if not isinstance(cal, dict):
        raise ValueError("Geen geldige back-up.")
    out = {}
    for side in ("left", "right"):
        d = cal.get(side)
        if not isinstance(d, dict) or set(d) != set(STICK_FIELDS):
            raise ValueError("Back-up mist gegevens voor '%s'." % side)
        out[side] = {f: _u16(d[f]) for f in STICK_FIELDS}
    for side in ("trig_left", "trig_right"):
        d = cal.get(side)
        if not isinstance(d, dict) or set(d) != set(TRIG_FIELDS):
            raise ValueError("Back-up mist gegevens voor '%s'." % side)
        out[side] = {f: _u16(d[f]) for f in TRIG_FIELDS}
    return out


def list_backups():
    items = []
    d = data_dir()
    for name in os.listdir(d):
        m = BACKUP_RE.match(name)
        if not m:
            continue
        try:
            with open(os.path.join(d, name)) as fh:
                cal = validate_cal(json.load(fh))
            when = datetime.datetime.strptime(m.group(2) + m.group(3), "%Y%m%d%H%M%S")
        except (OSError, ValueError):
            continue
        items.append({"name": name, "tag": m.group(1),
                      "label": TAG_LABELS.get(m.group(1), m.group(1)),
                      "time": when.isoformat(), "cal": cal})
    items.sort(key=lambda i: i["time"], reverse=True)
    return items


def load_backup(name_or_path, allow_path=False):
    """Laadt een back-up op bestandsnaam (uit de back-upmap); met allow_path ook een los pad."""
    if allow_path and (os.path.sep in name_or_path or os.path.exists(name_or_path)):
        path = name_or_path
    else:
        if not BACKUP_RE.match(name_or_path):
            raise ValueError("Ongeldige back-upnaam.")
        path = os.path.join(data_dir(), name_or_path)
    try:
        with open(path) as fh:
            return validate_cal(json.load(fh))
    except OSError as exc:
        raise ValueError("Back-up niet te lezen: %s" % exc)
    except json.JSONDecodeError:
        raise ValueError("Back-up is geen geldig JSON-bestand.")


def diff_cal(want, got):
    out = []
    for side, fields in (("left", STICK_FIELDS), ("right", STICK_FIELDS),
                         ("trig_left", TRIG_FIELDS), ("trig_right", TRIG_FIELDS)):
        for f in fields:
            if want[side][f] != got[side][f]:
                out.append("%s.%s: %d -> %d" % (side, f, want[side][f], got[side][f]))
    return out


def restore_calibration(mcu, cal):
    """Zet een volledige calibratie terug; bewaart eerst de huidige waarden."""
    cal = validate_cal(cal)
    pre = save_backup(mcu.read_calibration(), "voor-restore")
    mcu.write_all(cal)
    time.sleep(0.1)
    after = mcu.read_calibration()
    return {"pre_backup": os.path.basename(pre), "after": after,
            "mismatch": diff_cal(cal, after)}


# --------------------------------------------------------------------------
# Hulpfuncties voor de opdrachtregel
# --------------------------------------------------------------------------
def show_cal(cal):
    print("  Stick      eigenschap   waarde")
    for side, label in (("left", "links "), ("right", "rechts")):
        c = cal[side]
        print("  %s  X  stable=%5d  min=%5d  max=%5d" % (label, c["x_stable"], c["x_min"], c["x_max"]))
        print("  %s  Y  stable=%5d  min=%5d  max=%5d" % (label, c["y_stable"], c["y_min"], c["y_max"]))
    for side, label in (("trig_left", "LT"), ("trig_right", "RT")):
        c = cal[side]
        print("  trigger %s  stable=%5d  max=%5d" % (label, c["stable"], c["max"]))


def plausible(old, new):
    """Controleert dat een stick-wijziging klein genoeg en logisch is."""
    problems = []
    for ax in "xy":
        s0, lo0, hi0 = old[ax + "_stable"], old[ax + "_min"], old[ax + "_max"]
        s1, lo1, hi1 = new[ax + "_stable"], new[ax + "_min"], new[ax + "_max"]
        span = abs(hi0 - lo0) or 1
        for nm, a, b in (("stable", s0, s1), ("min", lo0, lo1), ("max", hi0, hi1)):
            if abs(a - b) > MAX_TOTAL_CHANGE * span:
                problems.append("%s_%s wijzigt te sterk (%d -> %d)" % (ax, nm, a, b))
        if (hi0 - s0) * (hi1 - s1) <= 0 or (s0 - lo0) * (s1 - lo1) <= 0:
            problems.append("%s: volgorde stable/min/max klopt niet meer" % ax)
    return problems


def pct(x):
    return "%+5.1f%%" % (x * 100)


def ask(question, default_yes=True):
    suffix = " [J/n] " if default_yes else " [j/N] "
    ans = input(question + suffix).strip().lower()
    if not ans:
        return default_yes
    return ans in ("j", "ja", "y", "yes")


def open_mcu(args):
    try:
        return connect_mcu(args.hidraw, args.swap_xy)
    except DeviceError as exc:
        sys.exit(str(exc))


def open_pad(args):
    return connect_pad(args.input)


# --------------------------------------------------------------------------
# Calibratie-algoritme
# --------------------------------------------------------------------------
def read_rest(pad, side, check, log=print, wait=None):
    # Stability is variation over time, not distance from zero.
    for attempt in range(REST_ATTEMPTS):
        mean, spread = pad.measure_rest(REST_SECS, side=side, check=check)
        if spread <= REST_SPREAD:
            return mean[side]
        if attempt + 1 < REST_ATTEMPTS:
            log("  Rustmeting schommelt %.1f procentpunt; opnieuw meten." % (spread * 100))
            if wait is not None:
                wait("Laat de %s volledig los en bevestig om opnieuw te meten." % _name(side).lower())
    raise DeviceError("%s: de rustwaarde bleef schommelen (%.1f procentpunt). "
                      "Dit is geen afwijzing op basis van de grootte van de afwijking."
                      % (_name(side), spread * 100))


def require_center(side, u):
    if max(map(abs, u)) > CENTER_TOL:
        raise DeviceError("%s: na correctie blijft X %s, Y %s over (doel: maximaal %.1f%%). "
                          "De vorige waarden worden zo mogelijk teruggezet."
                          % (_name(side), pct(u[0]), pct(u[1]), CENTER_TOL * 100))


def center_stick(mcu, pad, side, cur, log=print, check=lambda: None, wait=None):
    """
    Schuift 'stable' (het midden) in een gesloten lus tot de stick in rust op
    ~0% staat. Eerste stap uit het model u = (raw - stable)/(max - stable);
    daarna corrigeert een secant-stap op basis van wat er echt gemeten wordt,
    zodat ook een verkeerde eenheid of teken vanzelf wordt rechtgezet.
    """
    vals = dict(cur)
    hist = {"x": [], "y": []}
    best = None
    previous = None
    for it in range(MAX_ITERS + 1):
        check()
        u = read_rest(pad, side, check, log, wait)
        if previous is not None and wait is not None and (it == 1 or (
                max(map(abs, u)) > CENTER_TOL and max(abs(x-y) for x, y in zip(u, previous)) < 0.0005)):
            wait("Beweeg de %s kort en laat hem vanzelf terugveren. "
                 "Bevestig pas als je de stick weer volledig hebt losgelaten." % _name(side).lower())
            u = read_rest(pad, side, check, log, wait)
        if previous is not None and max(map(abs, u)) > CENTER_TOL and max(
                abs(x-y) for x, y in zip(u, previous)) < 0.0005:
            log("  De gemeten invoer reageert niet op de wijziging. Geen grotere correctie op basis van dezelfde meting.")
            break
        score = max(abs(u[0]), abs(u[1]))
        log("  meting %d: X %s  Y %s" % (it, pct(u[0]), pct(u[1])))
        if best is None or score < best[0]:
            best = (score, dict(vals), u)
        if score <= CENTER_TOL or it == MAX_ITERS:
            break
        for k, ax in enumerate("xy"):
            ui, S = u[k], vals[ax + "_stable"]
            hist[ax].append((S, ui))
            if abs(ui) <= CENTER_TOL:
                continue
            step = None
            if len(hist[ax]) >= 2:
                (S0, u0), (S1, u1) = hist[ax][-2], hist[ax][-1]
                if S1 != S0 and abs(u1 - u0) > 1e-4:
                    step = -u1 / ((u1 - u0) / (S1 - S0))
            if step is None:
                end = vals[ax + "_max"] if ui >= 0 else vals[ax + "_min"]
                step = abs(ui) * (end - S)
            span = abs(vals[ax + "_max"] - vals[ax + "_min"])
            step = max(-MAX_STEP * span, min(MAX_STEP * span, step))
            new_s = int(round(S + step))
            if new_s == S:
                new_s += 1 if step >= 0 else -1
            lo, hi = sorted((vals[ax + "_min"], vals[ax + "_max"]))
            vals[ax + "_stable"] = max(lo + 1, min(hi - 1, new_s))
        problems = plausible(cur, vals)
        if problems:
            log("  ! Wijziging afgebroken: " + "; ".join(problems))
            break
        check()
        mcu.write_stick(side, vals)
        previous = u
        time.sleep(SETTLE_SECS)
    if best[1] != vals:
        mcu.write_stick(side, best[1])
        time.sleep(SETTLE_SECS)
    return best[1], best[2]


def range_adjust(vals, ext):
    """Past min/max aan zodat de stick in elke richting net 100% haalt."""
    new, notes = dict(vals), []
    for ax in "xy":
        for sgn, key in (("+", ax + "_max"), ("-", ax + "_min")):
            obs = abs(ext[ax + sgn])
            tag = "%s%s" % (ax.upper(), sgn)
            if obs < MIN_SWEEP:
                notes.append("%s: te weinig beweging gemeten, overgeslagen" % tag)
            elif obs >= SATURATED:
                notes.append("%s: haalt al 100%%, ongewijzigd" % tag)
            else:
                s, e = vals[ax + "_stable"], vals[key]
                span = abs(vals[ax + "_max"] - vals[ax + "_min"])
                target = s + obs * RANGE_MARGIN * (e - s)
                target = max(e - MAX_STEP * span, min(e + MAX_STEP * span, target))
                new[key] = int(round(target))
                notes.append("%s: stick haalde %.1f%% -> bereik aangepast (%d -> %d)"
                             % (tag, obs * 100, e, new[key]))
    return new, notes


# --------------------------------------------------------------------------
# Begeleide calibratie (gedeeld door opdrachtregel en GUI)
# --------------------------------------------------------------------------
class CliUI:
    """Tekstversie van de gebruikersinterface voor run_calibration()."""

    def log(self, msg=""):
        print(msg)

    def step(self, n, steps, title):
        print("\nSTAP %d/%d - %s" % (n, len(steps), title))

    def show_cal(self, key, title, cal):
        print("\n" + title + ":")
        show_cal(cal)

    def wait(self, msg):
        print(msg)
        input("Druk op Enter om door te gaan...")

    def ask(self, question, default_yes=True):
        return ask(question, default_yes)

    def tick(self, label, ext, left):
        line = "  %s %2.0fs |" % (label, left)
        for s, tag in (("left", "L"), ("right", "R")):
            e = ext[s]
            line += " %s: X%+4.0f/%+4.0f Y%+4.0f/%+4.0f |" % (
                tag, e["x-"] * 100, e["x+"] * 100, e["y-"] * 100, e["y+"] * 100)
        sys.stdout.write("\r" + line)
        sys.stdout.flush()

    def tick_end(self):
        sys.stdout.write("\r" + " " * 100 + "\r")

    def check(self):
        pass


def _name(side):
    return "Linker stick" if side == "left" else "Rechter stick"


def rollback_sticks(mcu, cal, sides, ui):
    """Zet de sticks terug naar 'cal' als ze afwijken (gebruikt na annuleren/fout)."""
    try:
        now = mcu.read_calibration()
        for s in sides:
            if now[s] != cal[s]:
                mcu.write_stick(s, cal[s])
                ui.log("Oorspronkelijke waarden van de %s zijn teruggezet." % _name(s).lower())
    except Exception as exc:                      # noqa: BLE001
        ui.log("! Terugzetten mislukt (%s). Gebruik een back-up om te herstellen." % exc)


def run_calibration(mcu, pad, sides, no_range, force, ui):
    cal = mcu.read_calibration()
    backup = save_backup(cal, "voor-calibratie")
    steps = ["Nulpunt", "Nulpunt controleren"] if no_range else [
        "Nulpunt", "Uiteinden", "Uiteinden controleren", "Nulpunt controleren"]
    ui.show_cal("before", "Huidige calibratie", cal)
    ui.log("Back-up opgeslagen: %s" % os.path.basename(backup))
    work = {s: dict(cal[s]) for s in sides}
    try:
        ui.step(1, steps, "Nulpunt")
        ui.wait("Laat BEIDE sticks volledig los en blijf van de handheld af.")
        for s in sides:
            ui.log("%s:" % _name(s))
            work[s], final = center_stick(mcu, pad, s, work[s], ui.log, ui.check, ui.wait)
            require_center(s, final)
            ui.log("  -> midden X=%d, Y=%d  (restafwijking X %s, Y %s)" % (
                work[s]["x_stable"], work[s]["y_stable"], pct(final[0]), pct(final[1])))

        short = []
        if not no_range:
            ui.step(2, steps, "Uiteinden")
            ui.wait("Draai de sticks %d seconden langzaam en volledig langs de rand, "
                    "meerdere rondes, zodat elke richting de rand raakt." % SWEEP_SECS)
            ext = pad.sweep(SWEEP_SECS, "meten", ui.tick)
            ui.tick_end()
            for s in sides:
                missing = [d.upper() for d, v in ext[s].items() if abs(v) < MIN_SWEEP]
                if missing:
                    raise DeviceError("%s: onvoldoende beweging gemeten voor %s. Beweeg de stick langs de hele rand."
                                      % (_name(s), ", ".join(missing)))
            for s in sides:
                ui.check()
                new, notes = range_adjust(work[s], ext[s])
                ui.log("%s:" % _name(s))
                for n in notes:
                    ui.log("  " + n)
                problems = plausible(cal[s], new)
                if problems and not force:
                    raise DeviceError("%s: bereik niet toegepast: %s" % (_name(s), "; ".join(problems)))
                if new != work[s]:
                    mcu.write_stick(s, new)
                    work[s] = new
            time.sleep(SETTLE_SECS)

            ui.step(3, steps, "Uiteinden controleren")
            ui.wait("Draai de sticks nog eens %d seconden langs de rand om het resultaat te controleren."
                    % SWEEP_SECS)
            ext = pad.sweep(SWEEP_SECS, "controle", ui.tick)
            ui.tick_end()
            for s in sides:
                e = ext[s]
                ui.log("%s: X %s tot %s, Y %s tot %s" % (
                    _name(s), pct(e["x-"]).strip(), pct(e["x+"]).strip(),
                    pct(e["y-"]).strip(), pct(e["y+"]).strip()))
                if any(abs(v) < MIN_SWEEP for v in e.values()):
                    raise DeviceError("%s: de controle van de uiteinden was onvolledig." % _name(s))
                for d, v in e.items():
                    if abs(v) < SATURATED:
                        short.append("%s %s: %s" % (_name(s), d.upper(), pct(v).strip()))

        ui.step(len(steps), steps, "Nulpunt controleren")
        ui.wait("Laat de sticks nu weer volledig los. Het script controleert het nulpunt opnieuw.")
        for s in sides:
            u = read_rest(pad, s, ui.check, ui.log, ui.wait)
            ui.log("%s in rust: X %s, Y %s" % (_name(s), pct(u[0]), pct(u[1])))
            require_center(s, u)

        after = mcu.read_calibration()
        for s in sides:
            if after[s] != work[s]:
                raise DeviceError("%s: de teruggelezen kalibratie wijkt af van de ingestelde waarden." % _name(s))
        ui.show_cal("after", "Nieuwe calibratie", after)
        if short:
            warning = "Niet alle uiteinden halen %.1f%%: %s." % (SATURATED * 100, "; ".join(short))
            ui.log(warning)
            keep = ui.ask(warning + " Toch bewaren? Kies Nee om de oude waarden terug te zetten.", False)
        else:
            keep = ui.ask("Nulpunt gecontroleerd. Kalibratie bewaren? Kies Nee om de oude waarden terug te zetten.", False)
        ui.check()
        if not keep:
            rollback_sticks(mcu, cal, sides, ui)
        else:
            ui.log("Klaar. De waarden staan in de controller en blijven na een herstart behouden.")
        return {"backup": backup, "kept": bool(keep)}
    except BaseException:
        rollback_sticks(mcu, cal, sides, ui)
        raise


# --------------------------------------------------------------------------
# Opdrachten op de opdrachtregel
# --------------------------------------------------------------------------
def cmd_status(args):
    mcu = open_mcu(args)
    print("Controller: %s via %s" % (PID_NAMES.get(mcu.pid, hex(mcu.pid)), mcu.path))
    print("Huidige calibratie in de controller:")
    show_cal(mcu.read_calibration())


def cmd_backup(args):
    mcu = open_mcu(args)
    print("Back-up opgeslagen: " + save_backup(mcu.read_calibration(), "handmatig"))


def cmd_backups(args):
    items = list_backups()
    if not items:
        print("Geen back-ups gevonden in " + data_dir())
    for i in items:
        print("%s  %-32s %s" % (i["time"].replace("T", " "), i["label"], i["name"]))


def cmd_restore(args):
    cal = load_backup(args.file, allow_path=True)
    mcu = open_mcu(args)
    res = restore_calibration(mcu, cal)
    print("Teruggezet (oude waarden bewaard als %s). Controle:" % res["pre_backup"])
    show_cal(res["after"])
    if res["mismatch"]:
        print("Let op, afwijkingen na terugzetten: " + "; ".join(res["mismatch"]))


def cmd_reset(args):
    names = list(AXIS_ID) if args.axis == "all" else (
        ["left", "right"] if args.axis == "sticks" else [args.axis])
    mcu = open_mcu(args)
    print("Back-up: " + save_backup(mcu.read_calibration(), "voor-reset"))
    if not ask("Fabriekswaarden terugzetten voor: %s ?" % ", ".join(names), False):
        return
    for n in names:
        mcu.reset_axis(n)
    print("Klaar. Nieuwe waarden:")
    show_cal(mcu.read_calibration())


def cmd_set(args):
    mcu = open_mcu(args)
    cal = mcu.read_calibration()
    old = dict(cal[args.stick])
    new = dict(old)
    for ax, vals in (("x", args.x), ("y", args.y)):
        if vals:
            new[ax + "_stable"], new[ax + "_min"], new[ax + "_max"] = vals
    problems = plausible(old, new)
    if problems and not args.force:
        sys.exit("Geweigerd (gebruik --force om toch te schrijven):\n  " + "\n  ".join(problems))
    print("Back-up: " + save_backup(cal, "voor-set"))
    mcu.write_stick(args.stick, new)
    show_cal(mcu.read_calibration())


GRAB_HINT = ("De gamepad is exclusief overgenomen door een ander programma (meestal Steam: in Desktop "
             "Mode gebruikt Steam hem als muis). Sluit Steam af met 'steam -shutdown' en probeer opnieuw.")


def cmd_live(args):
    pad = open_pad(args)
    print("Live standen (omhoog/rechts = +). Ctrl+C om te stoppen.\n")
    try:
        while True:
            pad.pump(0.02)
            lx, ly = pad.u("left")
            rx, ry = pad.u("right")
            sys.stdout.write("\r  Links  X %s Y %s   |   Rechts  X %s Y %s   " % (
                pct(lx), pct(ly), pct(rx), pct(ry)))
            sys.stdout.flush()
    except KeyboardInterrupt:
        print()
    finally:
        pad.close()


def cmd_calibrate(args):
    mcu = open_mcu(args)
    try:
        if mcu.pid != PID_ALLY and not args.force:
            sys.exit("De begeleide calibratie is alleen opgezet voor de originele ROG Ally (Xbox360-modus).\n"
                     "Voor de Ally X: gebruik 'status', 'backup', 'restore', 'reset' of 'set'.")
        pad = open_pad(args)
        try:
            sides = ["left", "right"] if args.stick == "both" else [args.stick]
            run_calibration(mcu, pad, sides, args.no_range, args.force, CliUI())
        finally:
            pad.close()
    finally:
        mcu.close()


# --------------------------------------------------------------------------
# GUI: toestand van het programma
# --------------------------------------------------------------------------
class Wizard:
    """Voortgang van een begeleide calibratie, zichtbaar voor de browser."""

    def __init__(self):
        self.cv = threading.Condition()
        self.version = 0
        self.clear()

    def clear(self):
        self.status = "idle"        # idle | running | done | cancelled | error
        self.steps, self.step = [], 0
        self.log = []
        self.prompt = None
        self.sweep = None
        self.tables = {}
        self.backup = None
        self.kept = None
        self.error = None
        self.cancel = False
        self.answer = None
        self.version += 1

    def bump(self):
        self.version += 1

    def snapshot(self):
        return {"status": self.status, "steps": list(self.steps), "step": self.step,
                "log": list(self.log), "prompt": self.prompt, "sweep": self.sweep,
                "tables": dict(self.tables), "backup": self.backup,
                "kept": self.kept, "error": self.error}


class WizardUI:
    """GUI-versie van de gebruikersinterface voor run_calibration()."""

    def __init__(self, wiz):
        self.w = wiz
        self._last_tick = 0.0

    def check(self):
        if self.w.cancel:
            raise CalibrationCancelled()

    def log(self, msg=""):
        self.w.log.append(msg)
        self.w.bump()

    def step(self, n, steps, title):
        self.w.steps, self.w.step = list(steps), n
        self.w.bump()

    def show_cal(self, key, title, cal):
        self.w.tables[key] = cal
        self.w.bump()

    def _block(self, prompt):
        w = self.w
        with w.cv:
            w.prompt, w.answer = prompt, None
            w.bump()
            while w.answer is None and not w.cancel:
                w.cv.wait(0.2)
            answer = w.answer
            w.prompt = None
            w.bump()
            if w.cancel:
                raise CalibrationCancelled()
        return answer

    def wait(self, msg):
        self._block({"kind": "wait", "text": msg})

    def ask(self, question, default_yes=True):
        return bool(self._block({"kind": "ask", "text": question}))

    def tick(self, label, ext, left):
        self.check()
        now = time.time()
        if now - self._last_tick < 0.1:
            return
        self._last_tick = now
        self.w.sweep = {"label": label, "left": round(left, 1), "total": SWEEP_SECS,
                        "ext": {s: dict(e) for s, e in ext.items()}}
        self.w.bump()

    def tick_end(self):
        self.w.sweep = None
        self.w.bump()


class Ctx:
    """Alles wat de GUI-server deelt: apparaten, back-ups en de calibratiewizard."""

    def __init__(self, args):
        self.args = args
        self.lock = threading.RLock()
        self.mcu = None
        self.pad = None
        self.pad_name = None
        self.cal = None
        self.busy = False
        self.errors = {}
        self.wiz = Wizard()
        self.thread = None
        self._steam_t, self._steam = 0.0, False
        self.closing = False

    def _steam_active(self):
        now = time.monotonic()
        if now - self._steam_t > 2.0:
            self._steam_t = now
            try:
                self._steam = steam_running()
            except OSError:
                self._steam = False
        return self._steam

    # -- verbinding -------------------------------------------------------
    def connect(self, pad_path=None):
        with self.lock:
            self._need_idle()
            self.errors = {}
            if self.mcu is None:
                try:
                    self.mcu = connect_mcu(self.args.hidraw, self.args.swap_xy)
                except DeviceError as exc:
                    self.errors["mcu"] = str(exc)
            if self.mcu is not None:
                try:
                    self.cal = self.mcu.read_calibration()
                    if not list_backups():
                        save_backup(self.cal, "origineel")
                except Exception as exc:               # noqa: BLE001
                    self.errors["mcu"] = "Lezen uit de controller mislukt: %s" % exc
                    self.mcu.close()
                    self.mcu = None
            if pad_path or self.pad is None or self.pad.lost:
                if self.pad:
                    self.pad.close()
                    self.pad = None
                try:
                    path = pad_path or self.args.input
                    self.pad = connect_pad(path)
                    try:
                        self.pad.start_background()
                    except BaseException:
                        self.pad.close()
                        self.pad = None
                        raise
                    names = dict(find_gamepads())
                    self.pad_name = names.get(self.pad.path, self.pad.path)
                except DeviceError as exc:
                    self.errors["pad"] = str(exc)

    def close(self):
        with self.lock:
            self.closing = True
        with self.wiz.cv:
            self.wiz.cancel = True
            self.wiz.cv.notify_all()
        try:
            if self.thread:
                self.thread.join()
        finally:
            if self.pad:
                self.pad.close()
            if self.mcu:
                self.mcu.close()

    # -- toestand voor de browser -----------------------------------------
    def state(self):
        with self.lock:
            guided = bool(self.mcu) and (self.mcu.pid == PID_ALLY or self.args.force)
            pad_ok = self.pad is not None and self.pad.exclusive and not self.pad.lost
            if self.pad is not None and self.pad.lost and "pad" not in self.errors:
                self.errors["pad"] = "De gamepad is verdwenen (losgekoppeld of door Steam overgenomen)."
            steam = self._steam_active()
            return {
                "mcu": {"path": self.mcu.path, "guided": guided,
                        "name": PID_NAMES.get(self.mcu.pid, hex(self.mcu.pid))} if self.mcu else None,
                "pad": {"path": self.pad.path, "name": self.pad_name, "exclusive": True} if pad_ok else None,
                "steam": steam,
                "pads": [{"path": p, "name": n} for p, n in find_gamepads()],
                "errors": dict(self.errors),
                "cal": self.cal,
                "busy": self.busy,
                "backups": list_backups(),
                "data_dir": data_dir(),
                "wiz": self.wiz.snapshot(),
            }

    # -- acties -----------------------------------------------------------
    def _need_mcu(self):
        if self.mcu is None:
            raise DeviceError("Geen verbinding met de controller. Klik op 'Opnieuw verbinden'.")

    def _need_idle(self):
        if self.closing:
            raise Busy("Het script wordt afgesloten.")
        if self.busy:
            raise Busy("Er loopt een calibratie. Rond die eerst af of annuleer hem.")

    def handle(self, path, body):
        if path == "/api/connect":
            self.connect()
            with self.lock:
                if self.pad is None or self.pad.lost or not self.pad.exclusive:
                    raise DeviceError(self.errors.get("pad", "Geen exclusieve gamepadverbinding."))
            return {}
        if path == "/api/backup":
            with self.lock:
                self._need_mcu()
                self._need_idle()
                self.cal = self.mcu.read_calibration()
                return {"name": os.path.basename(save_backup(self.cal, "handmatig"))}
        if path == "/api/restore":
            with self.lock:
                self._need_mcu()
                self._need_idle()
                res = restore_calibration(self.mcu, load_backup(str(body.get("name", ""))))
                self.cal = res["after"]
                return {"pre_backup": res["pre_backup"], "mismatch": res["mismatch"]}
        if path == "/api/reset":
            which = body.get("which", "sticks")
            if which not in ("sticks", "all"):
                raise ValueError("Onbekende keuze.")
            with self.lock:
                self._need_mcu()
                self._need_idle()
                self.cal = self.mcu.read_calibration()
                name = os.path.basename(save_backup(self.cal, "voor-reset"))
                for n in (["left", "right"] if which == "sticks" else list(AXIS_ID)):
                    self.mcu.reset_axis(n)
                time.sleep(0.1)
                self.cal = self.mcu.read_calibration()
                return {"pre_backup": name}
        if path == "/api/steam/stop":
            return self.stop_steam()
        if path == "/api/calibrate/start":
            return self._start_wizard(body)
        if path in ("/api/calibrate/continue", "/api/calibrate/answer"):
            w = self.wiz
            with w.cv:
                kind = (w.prompt or {}).get("kind")
                if path.endswith("continue") and kind == "wait":
                    w.answer = True
                elif path.endswith("answer") and kind == "ask":
                    w.answer = bool(body.get("yes"))
                w.cv.notify_all()
            return {}
        if path == "/api/calibrate/cancel":
            with self.wiz.cv:
                self.wiz.cancel = True
                self.wiz.cv.notify_all()
            return {}
        if path == "/api/calibrate/clear":
            with self.lock:
                self._need_idle()
                self.wiz.clear()
            return {}
        raise ValueError("Onbekend pad.")

    def stop_steam(self):
        """Sluit Steam af op verzoek en probeer de gamepad exclusief te claimen."""
        with self.lock:
            self._need_idle()
            if not steam_shutdown():
                raise DeviceError("Steam kon niet automatisch worden afgesloten. Sluit Steam zelf af "
                                  "en klik op 'Opnieuw controleren'.")
            self._steam_t = 0.0
            end = time.monotonic() + 8
            while True:
                self.connect()
                if self.pad is not None and self.pad.exclusive and not self.pad.lost:
                    return {"released": True}
                if time.monotonic() >= end:
                    raise DeviceError(self.errors.get("pad", "De gamepad is nog niet beschikbaar."))
                time.sleep(0.4)

    def _start_wizard(self, body):
        with self.lock:
            self._need_idle()
            self._need_mcu()
            if self.pad is None or self.pad.lost or not self.pad.exclusive:
                raise DeviceError("Geen exclusieve gamepadverbinding; de sticks kunnen niet worden gemeten.")
            if self.mcu.pid != PID_ALLY and not self.args.force:
                raise DeviceError("De begeleide calibratie is alleen voor de originele ROG Ally.")
            stick = body.get("stick", "both")
            if stick not in ("both", "left", "right"):
                raise ValueError("Onbekende stick.")
            sides = ["left", "right"] if stick == "both" else [stick]
            no_range = not body.get("range", True)
            self.wiz.clear()
            self.wiz.status = "running"
            self.busy = True
            self.thread = threading.Thread(target=self._run_wizard, args=(sides, no_range), daemon=True)
            self.thread.start()
        return {}

    def _run_wizard(self, sides, no_range):
        w = self.wiz
        ui = WizardUI(w)
        try:
            res = run_calibration(self.mcu, self.pad, sides, no_range, self.args.force, ui)
            w.backup, w.kept = os.path.basename(res["backup"]), res["kept"]
            w.status = "done"
        except CalibrationCancelled:
            w.status = "cancelled"
            ui.log("Calibratie geannuleerd.")
        except BaseException as exc:                   # noqa: BLE001
            w.status, w.error = "error", str(exc)
        finally:
            try:
                self.cal = self.mcu.read_calibration()
            except Exception:                           # noqa: BLE001
                pass
            with self.lock:
                self.busy = False
            w.prompt, w.sweep = None, None
            w.bump()


# --------------------------------------------------------------------------
# GUI: HTTP-server (alleen loopback, zonder token in de URL)
# --------------------------------------------------------------------------
class Handler(BaseHTTPRequestHandler):
    server_version = "AllyCalibrate/2"

    def log_message(self, fmt, *args):
        pass

    def _headers(self, code, ctype, length=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        if length is not None:
            self.send_header("Content-Length", str(length))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Content-Security-Policy",
                         "default-src 'none'; script-src 'unsafe-inline'; "
                         "style-src 'unsafe-inline'; connect-src 'self'")

    def _send(self, code, body, ctype):
        self._headers(code, ctype, len(body))
        self.end_headers()
        self.wfile.write(body)

    def _json(self, obj, code=200):
        self._send(code, json.dumps(obj).encode("utf-8"), "application/json; charset=utf-8")

    def _local_host(self):
        hosts = self.headers.get_all("Host", [])
        if len(hosts) != 1:
            return None
        host = hosts[0].lower()
        if host in ("127.0.0.1:%d" % self.server.port, "localhost:%d" % self.server.port):
            return host
        return None

    def _local_post(self):
        host = self._local_host()
        return (host is not None
                and self.headers.get_all("Origin", []) == ["http://" + host]
                and self.headers.get("X-Ally-Request") == "1"
                and self.headers.get_content_type() == "application/json"
                and not self.headers.get("Transfer-Encoding"))

    def _event(self, name, data):
        self.wfile.write(("event: %s\ndata: %s\n\n" % (name, json.dumps(data))).encode("utf-8"))
        self.wfile.flush()

    def do_GET(self):
        u = urlsplit(self.path)
        if not self._local_host():
            return self._send(403, "Geen toegang. Open de link die het script in de terminal toont.".encode(),
                              "text/plain; charset=utf-8")
        ctx = self.server.ctx
        if u.path in ("/", "/index.html"):
            return self._send(200, PAGE.encode("utf-8"), "text/html; charset=utf-8")
        if u.path == "/api/state":
            return self._json(ctx.state())
        if u.path == "/api/events":
            return self._sse(ctx)
        self._send(404, b"Niet gevonden", "text/plain; charset=utf-8")

    def _sse(self, ctx):
        self._headers(200, "text/event-stream")
        self.end_headers()
        last_ver, last_live, last_beat = -1, 0.0, time.time()
        try:
            while True:
                now = time.time()
                if ctx.wiz.version != last_ver:
                    last_ver = ctx.wiz.version
                    self._event("wiz", ctx.wiz.snapshot())
                pad = ctx.pad
                if pad is not None and not pad.lost:
                    if now - last_live >= 0.02:
                        lx, ly = pad.u("left")
                        rx, ry = pad.u("right")
                        self._event("live", [round(lx, 4), round(ly, 4), round(rx, 4), round(ry, 4)])
                        last_live = now
                elif now - last_live >= 0.5:
                    self._event("live", None)
                    last_live = now
                if now - last_beat > 10:
                    self.wfile.write(b": ping\n\n")
                    self.wfile.flush()
                    last_beat = now
                time.sleep(0.01)
        except (BrokenPipeError, ConnectionResetError, OSError):
            return

    def do_POST(self):
        u = urlsplit(self.path)
        if not self._local_post():
            return self._send(403, b"Geen toegang.", "text/plain; charset=utf-8")
        try:
            lengths = self.headers.get_all("Content-Length", [])
            if len(lengths) != 1 or not re.fullmatch(r"[0-9]{1,5}", lengths[0]):
                raise ValueError("Ongeldige verzoeklengte.")
            n = int(lengths[0])
            if not 1 <= n <= 65536:
                raise ValueError("Ongeldige verzoeklengte.")
            body = json.loads(self.rfile.read(n))
            if not isinstance(body, dict):
                raise ValueError("Ongeldig verzoek.")
            if u.path == "/api/quit":
                self._json({"ok": True})
                threading.Thread(target=self.server.shutdown, daemon=True).start()
                return
            res = self.server.ctx.handle(u.path, body)
            self._json(dict(res or {}, ok=True))
        except Busy as exc:
            self._json({"ok": False, "error": str(exc)}, 409)
        except (ValueError, KeyError, DeviceError, RuntimeError, OSError) as exc:
            self._json({"ok": False, "error": str(exc)}, 400)
        except Exception as exc:                        # noqa: BLE001
            self._json({"ok": False, "error": "Interne fout: %s" % exc}, 500)


def user_env(user):
    """Omgeving om een programma als de gewone gebruiker te starten (het script draait als root)."""
    pw = pwd.getpwnam(user)
    run = "/run/user/%d" % pw.pw_uid
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "HOME": pw.pw_dir,
           "USER": user, "XDG_RUNTIME_DIR": run,
           "DBUS_SESSION_BUS_ADDRESS": "unix:path=%s/bus" % run,
           "DISPLAY": os.environ.get("DISPLAY", ":0")}
    if os.environ.get("XAUTHORITY"):
        env["XAUTHORITY"] = os.environ["XAUTHORITY"]
    if os.path.exists(run + "/wayland-0"):
        env["WAYLAND_DISPLAY"] = "wayland-0"
    return env


def steam_running():
    """True als de Steam-client draait."""
    for pid in os.listdir("/proc"):
        if pid.isdigit():
            try:
                with open("/proc/%s/comm" % pid) as fh:
                    if fh.read().strip() == "steam":
                        return True
            except OSError:
                pass
    return False


def steam_shutdown(timeout=30):
    """Vraagt Steam netjes af te sluiten (als de gewone gebruiker) en wacht tot hij weg is."""
    user = invoking_user()
    if not user or not shutil.which("runuser") or not shutil.which("steam"):
        return False
    if not steam_running():
        return True                      # nooit 'steam -shutdown' starten als Steam niet draait
    try:
        subprocess.Popen(["runuser", "-u", user, "--", "steam", "-shutdown"],
                         env=user_env(user), stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL, start_new_session=True)
    except OSError:
        return False
    end = time.time() + timeout
    while time.time() < end:
        if not steam_running():
            return True
        time.sleep(0.5)
    return False


def open_browser(url):
    """Opent de link als de gewone gebruiker (het script zelf draait als root)."""
    user = invoking_user()
    try:
        if user and shutil.which("runuser"):
            env = user_env(user)
            subprocess.Popen(["runuser", "-u", user, "--", "xdg-open", url], env=env,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                             start_new_session=True)
            return True
        if shutil.which("xdg-open"):
            subprocess.Popen(["xdg-open", url], stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL, start_new_session=True)
            return True
    except Exception:                                   # noqa: BLE001
        pass
    return False


def make_server(ctx, port=8765):
    if not 1 <= port <= 65535:
        raise ValueError("Kies een poort tussen 1 en 65535.")
    try:
        srv = ThreadingHTTPServer(("127.0.0.1", port), Handler)
    except OSError as exc:
        if exc.errno == errno.EADDRINUSE:
            raise DeviceError("Poort %d is bezet. Kies een andere met gui --port." % port) from exc
        raise
    srv.daemon_threads = True
    srv.ctx, srv.port = ctx, srv.server_address[1]
    return srv


INPUTPLUMBER_UNIT = "inputplumber.service"


def inputplumber_ctl(systemctl, *args):
    return subprocess.run([systemctl, *args], capture_output=True, text=True, timeout=30)


@contextmanager
def pause_inputplumber():
    systemctl = shutil.which("systemctl")
    if systemctl is None:
        yield
        return
    try:
        info = inputplumber_ctl(systemctl, "show", "--property=LoadState,ActiveState", INPUTPLUMBER_UNIT)
    except subprocess.TimeoutExpired as exc:
        raise DeviceError("Status van InputPlumber opvragen duurde te lang.") from exc
    props = dict(line.split("=", 1) for line in info.stdout.splitlines() if "=" in line)
    if props.get("LoadState") == "not-found":
        yield
        return
    state = props.get("ActiveState")
    if info.returncode or state not in ("active", "inactive", "failed"):
        raise DeviceError("Status van InputPlumber niet betrouwbaar vastgesteld: %s"
                          % (info.stderr.strip() or state or "onbekend"))
    if state != "active":
        yield
        return
    try:
        print("InputPlumber tijdelijk stoppen. Houd een fysiek toetsenbord bij de hand.", flush=True)
        try:
            stopped = inputplumber_ctl(systemctl, "stop", INPUTPLUMBER_UNIT)
        except subprocess.TimeoutExpired as exc:
            raise DeviceError("InputPlumber stoppen duurde te lang.") from exc
        if stopped.returncode:
            raise DeviceError("InputPlumber kon niet worden gestopt: %s"
                              % (stopped.stderr.strip() or stopped.returncode))
        yield
    finally:
        try:
            started = inputplumber_ctl(systemctl, "start", INPUTPLUMBER_UNIT)
            if started.returncode:
                raise DeviceError(started.stderr.strip() or str(started.returncode))
            print("InputPlumber is weer gestart.", flush=True)
        except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
            print("LET OP: InputPlumber opnieuw starten mislukt (%s). Voer uit: "
                  "sudo systemctl start inputplumber.service" % exc, file=sys.stderr, flush=True)


def cmd_gui(args):
    ctx = Ctx(args)
    srv = make_server(ctx, getattr(args, "port", 8765))
    try:
        with pause_inputplumber():
            try:
                ctx.connect()
                url = "http://127.0.0.1:%d/" % srv.port
                print("Ally-calibratie draait. Open deze link in de browser:\n\n  %s\n" % url, flush=True)
                for key in ("mcu", "pad"):
                    if key in ctx.errors:
                        print("Let op (%s): %s" % ("controller" if key == "mcu" else "gamepad", ctx.errors[key]))
                if not getattr(args, "no_browser", False) and not open_browser(url):
                    print("(De browser kon niet automatisch worden geopend; open de link zelf.)")
                print("Stoppen: Ctrl+Shift+F8 in de webpagina, Ctrl+C in Konsole of 'Afsluiten' in de GUI.")
                srv.serve_forever()
            finally:
                ctx.close()
    except KeyboardInterrupt:
        print("\nAfgesloten.")
    finally:
        srv.server_close()


# --------------------------------------------------------------------------
# GUI: de webpagina (alles ingebed, werkt zonder internet)
# --------------------------------------------------------------------------
PAGE = r'''<!doctype html>
<html lang="nl">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>Ally stickcalibratie</title>
<style>
:root{
  --ui:"Noto Sans","Cantarell","Segoe UI",system-ui,sans-serif;
  --mono:"Noto Sans Mono","DejaVu Sans Mono",ui-monospace,monospace;
  --bg:#17212b;--panel:#1f2c39;--panel2:#273848;--line:#3b4d60;--ink:#e8eef4;--mute:#9aabbb;
  --left:#58c7d6;--right:#f0b650;--ok:#7fcb86;--bad:#f0766c;--focus:#a9d0ff;
  --btn:#2e4256;color-scheme:dark;
}
@media (prefers-color-scheme:light){
  :root{--bg:#eef2f5;--panel:#ffffff;--panel2:#f1f5f8;--line:#c6d2dd;--ink:#17212b;--mute:#52667a;
    --left:#0d7a89;--right:#a5660b;--ok:#2c7a39;--bad:#b3332b;--focus:#1a5fb4;--btn:#e2e9ef;color-scheme:light}
}
*{box-sizing:border-box}
html,body{height:100%;margin:0}
body{background:var(--bg);color:var(--ink);font:17px/1.45 var(--ui)}
:focus-visible{outline:3px solid var(--focus);outline-offset:2px}
.app{display:grid;grid-template-columns:230px minmax(0,1fr);height:100%}
.rail{background:var(--panel);border-right:1px solid var(--line);padding:20px 14px;display:flex;flex-direction:column;gap:20px;overflow:auto}
.brand{font-size:20px;font-weight:700;margin:0 6px}
.tabs{display:flex;flex-direction:column;gap:6px}
.tab{text-align:left;min-height:48px;padding:0 14px;border:1px solid transparent;border-radius:8px;background:none;color:var(--mute);font:inherit;font-weight:600;cursor:pointer}
.tab:hover{color:var(--ink)}
.tab[aria-selected=true]{background:var(--panel2);color:var(--ink);border-color:var(--line)}
.status{margin-top:auto;display:grid;gap:12px;font-size:14px;color:var(--mute)}
.status .row{display:grid;grid-template-columns:12px minmax(0,1fr);gap:8px}
.status b{color:var(--ink);display:block;font-weight:600}
.status small{display:block;overflow-wrap:anywhere}
.dot{width:10px;height:10px;border-radius:50%;margin-top:6px;background:var(--bad)}
.dot.ok{background:var(--ok)}
.rail-btns{display:grid;gap:8px}
main{overflow:auto;padding:24px 28px 40px}
.screen[hidden],[hidden]{display:none!important}
h2{font-size:26px;line-height:1.2;margin:0 0 6px}
h3{font-size:19px;margin:0}
.lede{color:var(--mute);margin:0 0 20px;max-width:64ch}
.btn{min-height:48px;padding:0 20px;border-radius:8px;border:1px solid var(--line);background:var(--btn);color:var(--ink);font:inherit;font-weight:600;cursor:pointer}
.btn:hover{border-color:var(--mute)}
.btn.primary{background:var(--ink);color:var(--bg);border-color:var(--ink)}
.btn.danger{background:none;border-color:var(--bad);color:var(--bad)}
.btn.small{min-height:40px;padding:0 14px;font-size:15px}
.btn:disabled{opacity:.45;cursor:not-allowed}
.bar{display:flex;gap:12px;flex-wrap:wrap;margin-top:18px}
.notice{border:1px solid var(--line);border-left:5px solid var(--mute);background:var(--panel);border-radius:6px;padding:12px 16px;margin:0 0 20px;max-width:70ch}
.notice.bad{border-left-color:var(--bad)}
.notice.ok{border-left-color:var(--ok)}
.notice p{margin:0 0 8px}
#alert .bar{margin:4px 0 0}
.plots{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:30px;max-width:1040px}
.plot{min-width:0}
.plot-head{display:flex;align-items:center;gap:10px;margin-bottom:10px}
.swatch{width:6px;height:24px;border-radius:2px;background:var(--left)}
.plot.right .swatch{background:var(--right)}
.stage{width:min(100%,58vh);margin:0 auto}
.stage canvas{display:block;width:100%;aspect-ratio:1/1}
.read{display:flex;gap:26px;margin:12px 0 4px;justify-content:center}
.read dt{color:var(--mute);font-size:14px}
.read dd{margin:0;font-size:30px;font-weight:600;font-variant-numeric:tabular-nums;min-width:5.4ch}
.peaks{color:var(--mute);font-size:14px;text-align:center;margin:4px 0 0;font-variant-numeric:tabular-nums;white-space:pre}
.plot.mini .stage{width:100%}
.plot.mini .read{gap:14px;margin-top:8px}
.plot.mini .read dd{font-size:20px;min-width:5ch}
.plot.mini .read div:nth-child(3),.plot.mini .peaks{display:none}
.grid2{display:grid;grid-template-columns:minmax(0,1.1fr) minmax(0,1fr);gap:28px;align-items:start}
.panel{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:18px 20px;margin-bottom:18px}
.opts{display:grid;gap:12px;margin:14px 0 18px}
.opts label{display:flex;gap:10px;align-items:center;min-height:36px}
.opts input{width:20px;height:20px}
.steps{display:flex;gap:10px;list-style:none;padding:0;margin:0 0 16px}
.steps li{flex:1;border-top:4px solid var(--line);padding-top:8px;color:var(--mute);font-weight:600}
.steps li.now{border-top-color:var(--ink);color:var(--ink)}
.steps li.past{border-top-color:var(--ok);color:var(--ink)}
.msg{font-size:19px;margin:0 0 14px;min-height:2.9em}
.meter{height:12px;border-radius:6px;background:var(--panel2);border:1px solid var(--line);overflow:hidden}
.meter i{display:block;height:100%;width:0;background:var(--ink)}
.ext{color:var(--mute);font-size:14px;margin:8px 0 0;font-variant-numeric:tabular-nums}
pre.log{background:var(--panel2);border:1px solid var(--line);border-radius:8px;padding:12px;margin:14px 0 0;max-height:240px;overflow:auto;font:14px/1.55 var(--mono);white-space:pre-wrap}
table.cmp{border-collapse:collapse;width:100%;font-variant-numeric:tabular-nums}
.cmp th,.cmp td{padding:7px 10px;border-bottom:1px solid var(--line);text-align:left}
.cmp th{color:var(--mute);font-weight:600;font-size:14px}
.cmp td.n,.cmp th.n{text-align:right}
.cmp tr.diff td{font-weight:700}
.cmp tr.diff td:first-child{box-shadow:inset 4px 0 0 var(--right)}
.bak{display:grid;grid-template-columns:minmax(260px,400px) minmax(0,1fr);gap:26px;align-items:start}
.blist{display:grid;gap:8px}
.brow{display:block;width:100%;text-align:left;border:1px solid var(--line);background:var(--panel);color:var(--ink);border-radius:8px;padding:12px 14px;font:inherit;cursor:pointer;min-height:64px}
.brow:hover{border-color:var(--mute)}
.brow[aria-pressed=true]{border-color:var(--ink);box-shadow:inset 5px 0 0 var(--ink)}
.brow b{display:block}
.brow span{color:var(--mute);font-size:14px}
.modal{position:fixed;inset:0;background:rgba(0,0,0,.55);display:grid;place-items:center;padding:20px;z-index:10}
.dialog{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:24px;max-width:520px;width:100%}
.dialog p{margin:10px 0 20px}
.dialog .bar{margin:0;justify-content:flex-end}
.toast{position:fixed;left:50%;bottom:22px;transform:translateX(-50%);max-width:min(92vw,720px);background:var(--panel);border:1px solid var(--line);border-left:6px solid var(--mute);border-radius:8px;padding:14px 18px;z-index:20;box-shadow:0 6px 24px rgba(0,0,0,.35)}
.toast.ok{border-left-color:var(--ok)}
.toast.bad{border-left-color:var(--bad)}
@media (max-width:900px){
  .app{grid-template-columns:1fr;grid-template-rows:auto minmax(0,1fr)}
  .rail{flex-direction:row;flex-wrap:wrap;align-items:center;border-right:0;border-bottom:1px solid var(--line);padding:10px 12px;gap:10px}
  .tabs{flex-direction:row}
  .status{display:none}
  .plots,.grid2,.bak{grid-template-columns:1fr}
}
@media (prefers-reduced-motion:reduce){*{scroll-behavior:auto!important}}
.quit-hint{font-size:13px;color:var(--mute);margin:0 6px}
.quit-hint kbd{font-family:var(--mono)}
</style>
</head>
<body>
<div class="app">
  <nav class="rail" aria-label="Schermen">
    <h1 class="brand">Ally sticks</h1>
    <small class="quit-hint">Stoppen: <kbd>Ctrl</kbd>+<kbd>Shift</kbd>+<kbd>F8</kbd></small>
    <div class="tabs" role="tablist">
      <button class="tab" role="tab" data-tab="live" aria-selected="true">Live</button>
      <button class="tab" role="tab" data-tab="cal" aria-selected="false">Calibreren</button>
      <button class="tab" role="tab" data-tab="bak" aria-selected="false">Back-ups</button>
    </div>
    <div class="status" id="status"></div>
  </nav>
  <main>
    <div id="alert" class="notice bad" hidden role="alert"><p id="alert-text"></p><div class="bar" id="alert-bar"></div></div>
    <section id="tab-live" class="screen"></section>
    <section id="tab-cal" class="screen" hidden></section>
    <section id="tab-bak" class="screen" hidden></section>
  </main>
</div>
<div id="modal" class="modal" hidden role="dialog" aria-modal="true" aria-labelledby="m-title">
  <div class="dialog">
    <h3 id="m-title"></h3>
    <p id="m-body"></p>
    <div class="bar"><button class="btn" id="m-no">Annuleren</button><button class="btn" id="m-ok"></button></div>
  </div>
</div>
<div id="toast" class="toast" hidden role="status"></div>
<script>
'use strict';
const $ = (s, r = document) => r.querySelector(s);
function h(tag, props, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(props || {})) {
    if (k.startsWith('on')) e.addEventListener(k.slice(2), v);
    else if (v === true) e.setAttribute(k, '');
    else if (v !== false && v != null) e.setAttribute(k, v);
  }
  for (const c of kids.flat()) if (c != null) e.append(c);
  return e;
}
async function api(path, body) {
  const opt = body === undefined ? {} : {method: 'POST', headers: {'Content-Type': 'application/json', 'X-Ally-Request': '1'}, body: JSON.stringify(body)};
  const r = await fetch(path, opt);
  let data = {};
  try { data = await r.json(); } catch (e) { /* geen JSON */ }
  if (!r.ok || data.ok === false) throw new Error(data.error || ('Fout ' + r.status));
  return data;
}
const nf = new Intl.NumberFormat('nl-NL', {minimumFractionDigits: 1, maximumFractionDigits: 1});
const pct = (v, sign = true) => (sign && v > 0.00004 ? '+' : '') + nf.format(v * 100) + '%';

let S = null, W = null, selected = null, prevStatus = 'idle', prevSweep = false, toastTimer = 0;
const plots = [];

function toast(msg, kind) {
  const t = $('#toast');
  t.textContent = msg; t.className = 'toast ' + (kind || ''); t.hidden = false;
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => { t.hidden = true; }, kind === 'bad' ? 12000 : 6000);
}
$('#toast').addEventListener('click', () => { $('#toast').hidden = true; });

function confirmBox(title, body, okLabel, danger) {
  return new Promise(res => {
    const m = $('#modal'), ok = $('#m-ok'), no = $('#m-no');
    $('#m-title').textContent = title; $('#m-body').textContent = body;
    ok.textContent = okLabel; ok.className = 'btn ' + (danger ? 'danger' : 'primary');
    const done = v => { m.hidden = true; ok.onclick = no.onclick = null; res(v); };
    ok.onclick = () => done(true); no.onclick = () => done(false);
    m.hidden = false; no.focus();
  });
}

/* ---------- gedeelde gegevens ---------- */
const FIELDS = [['x_stable', 'X midden'], ['x_min', 'X min'], ['x_max', 'X max'], ['y_stable', 'Y midden'], ['y_min', 'Y min'], ['y_max', 'Y max']];
function rows(cal, sticksOnly) {
  const out = [];
  if (!cal) return out;
  for (const [s, n] of [['left', 'Linker stick'], ['right', 'Rechter stick']])
    for (const [f, l] of FIELDS) out.push([n + ' ' + l, cal[s][f]]);
  if (!sticksOnly)
    for (const [s, n] of [['trig_left', 'Trigger links'], ['trig_right', 'Trigger rechts']]) {
      out.push([n + ' midden', cal[s].stable]); out.push([n + ' max', cal[s].max]);
    }
  return out;
}
const when = iso => new Date(iso).toLocaleString('nl-NL', {dateStyle: 'medium', timeStyle: 'medium'});

/* ---------- stickweergave ---------- */
const BINS = 72;
let COL = null;
function colors() {
  if (!COL) {
    const s = getComputedStyle(document.documentElement), g = n => s.getPropertyValue(n).trim();
    COL = {left: g('--left'), right: g('--right'), line: g('--line'), panel: g('--panel'), ink: g('--ink')};
  }
  return COL;
}
matchMedia('(prefers-color-scheme: light)').addEventListener('change', () => { COL = null; plots.forEach(p => { p.dirty = true; }); });

class Plot {
  constructor(host, side, title, mini) {
    this.side = side; this.x = 0; this.y = 0; this.dirty = true;
    this.env = new Float32Array(BINS);
    this.canvas = h('canvas', {'aria-label': title});
    this.rd = {};
    const mk = (k, lab) => { this.rd[k] = h('dd', {}, '0,0%'); return h('div', {}, h('dt', {}, lab), this.rd[k]); };
    this.peaks = h('p', {class: 'peaks'});
    host.append(h('div', {class: 'plot ' + side + (mini ? ' mini' : '')},
      h('div', {class: 'plot-head'}, h('span', {class: 'swatch'}), h('h3', {}, title)),
      h('div', {class: 'stage'}, this.canvas),
      h('dl', {class: 'read'}, mk('x', 'X'), mk('y', 'Y'), mk('r', 'Uitslag')),
      this.peaks));
    this.clear();
  }
  clear() { this.env.fill(0); this.pk = {xn: 0, xp: 0, yn: 0, yp: 0}; this.dirty = true; }
  push(x, y) {
    this.x = x; this.y = y;
    const r = Math.hypot(x, y);
    const b = Math.min(BINS - 1, Math.floor(((Math.atan2(y, x) + Math.PI) / (2 * Math.PI)) * BINS));
    if (r > this.env[b]) this.env[b] = Math.min(r, 1.05);
    const p = this.pk;
    p.xn = Math.min(p.xn, x); p.xp = Math.max(p.xp, x); p.yn = Math.min(p.yn, y); p.yp = Math.max(p.yp, y);
    this.dirty = true;
  }
  text() {
    this.rd.x.textContent = pct(this.x); this.rd.y.textContent = pct(this.y);
    this.rd.r.textContent = pct(Math.min(Math.hypot(this.x, this.y), 9.99), false);
    const p = this.pk;
    this.peaks.textContent = 'Uitersten  X ' + pct(p.xn) + ' / ' + pct(p.xp) + '   Y ' + pct(p.yn) + ' / ' + pct(p.yp);
  }
  draw() {
    const c = this.canvas, dpr = window.devicePixelRatio || 1;
    const px = Math.round(c.clientWidth * dpr);
    if (!px) return;
    if (c.width !== px) { c.width = px; c.height = px; }
    const g = c.getContext('2d'), col = colors(), color = this.side === 'left' ? col.left : col.right;
    const W = px, cx = W / 2, R = W / 2 - W * 0.035;
    g.clearRect(0, 0, W, W);
    g.fillStyle = col.panel; g.beginPath(); g.arc(cx, cx, R, 0, 7); g.fill();
    g.strokeStyle = col.line; g.lineWidth = dpr;
    for (const f of [0.25, 0.5, 0.75]) { g.beginPath(); g.arc(cx, cx, R * f, 0, 7); g.stroke(); }
    g.beginPath(); g.moveTo(cx - R, cx); g.lineTo(cx + R, cx); g.moveTo(cx, cx - R); g.lineTo(cx, cx + R); g.stroke();
    g.lineWidth = 2 * dpr; g.beginPath(); g.arc(cx, cx, R, 0, 7); g.stroke();
    g.beginPath();
    for (let i = 0; i <= BINS; i++) {
      const b = i % BINS, a = (b + 0.5) / BINS * 2 * Math.PI - Math.PI, rr = Math.min(this.env[b], 1) * R;
      const X = cx + Math.cos(a) * rr, Y = cx - Math.sin(a) * rr;
      if (i) g.lineTo(X, Y); else g.moveTo(X, Y);
    }
    g.closePath(); g.fillStyle = color + '38'; g.fill();
    g.strokeStyle = color; g.lineWidth = 1.5 * dpr; g.stroke();
    g.lineWidth = 6 * dpr;
    for (let b = 0; b < BINS; b++) {
      if (this.env[b] < 0.995) continue;
      const a0 = b / BINS * 2 * Math.PI - Math.PI, a1 = (b + 1) / BINS * 2 * Math.PI - Math.PI;
      g.beginPath(); g.arc(cx, cx, R, -a1, -a0); g.stroke();
    }
    let x = this.x, y = this.y; const rr = Math.hypot(x, y);
    if (rr > 1) { x /= rr; y /= rr; }
    const X = cx + x * R, Y = cx - y * R;
    g.strokeStyle = color; g.lineWidth = 2 * dpr; g.beginPath(); g.moveTo(cx, cx); g.lineTo(X, Y); g.stroke();
    g.fillStyle = col.ink; g.beginPath(); g.arc(X, Y, 8 * dpr, 0, 7); g.fill();
    g.strokeStyle = color; g.lineWidth = 3 * dpr; g.stroke();
  }
}
function frame() {
  for (const p of plots) if (p.dirty && p.canvas.offsetParent !== null) { p.dirty = false; p.text(); p.draw(); }
  requestAnimationFrame(frame);
}
function addPlots(host, mini) {
  plots.push(new Plot(host, 'left', 'Linker stick', mini), new Plot(host, 'right', 'Rechter stick', mini));
}
window.addEventListener('resize', () => plots.forEach(p => { p.dirty = true; }));

/* ---------- tabs en status ---------- */
function showTab(name) {
  for (const t of document.querySelectorAll('.tab')) t.setAttribute('aria-selected', String(t.dataset.tab === name));
  for (const s of document.querySelectorAll('.screen')) s.hidden = s.id !== 'tab-' + name;
  plots.forEach(p => { p.dirty = true; });
  if (name === 'bak') refresh();
}
document.querySelectorAll('.tab').forEach(t => t.addEventListener('click', () => showTab(t.dataset.tab)));

function renderStatus() {
  const box = $('#status'); box.textContent = '';
  const row = (ok, title, text) => h('div', {class: 'row'}, h('span', {class: 'dot' + (ok ? ' ok' : '')}), h('div', {}, h('b', {}, title), h('small', {}, text)));
  const e = S.errors || {};
  box.append(
    row(!!S.mcu, 'Controller', S.mcu ? S.mcu.name + ' (' + S.mcu.path + ')' : (e.mcu || 'Niet verbonden')),
    row(!!S.pad?.exclusive, 'Gamepad', S.pad ? S.pad.name + ' (exclusief in gebruik)' : (e.pad || 'Niet verbonden')),
    h('div', {class: 'rail-btns'},
      h('button', {class: 'btn small', onclick: reconnect}, 'Opnieuw verbinden'),
      h('button', {class: 'btn small', 'aria-keyshortcuts': 'Control+Shift+F8', onclick: quit}, 'Afsluiten')));
  renderAlert();
}
let alertSig = '';
function renderAlert() {
  const box = $('#alert'), bar = $('#alert-bar'), e = S.errors || {};
  let text = '';
  if (!S.pad) text = (e.pad || 'Er is geen gamepad verbonden.') + (S.steam ? ' Steam draait en kan de gamepad hebben overgenomen.' : '');
  box.hidden = !text;
  const sig = text + '|' + !!S.steam;
  if (!text || sig === alertSig) { if (!text) alertSig = ''; return; }
  alertSig = sig;
  $('#alert-text').textContent = text;
  bar.textContent = '';
  if (S.steam) bar.append(h('button', {class: 'btn primary small', onclick: ev => stopSteam(ev.currentTarget)}, 'Steam afsluiten'));
  bar.append(h('button', {class: 'btn small', onclick: reconnect}, 'Opnieuw controleren'));
}
async function stopSteam(btn) {
  btn.disabled = true; btn.textContent = 'Steam wordt afgesloten...';
  try {
    const r = await api('/api/steam/stop', {});
    toast(r.released ? 'Steam is afgesloten. Het script heeft de gamepad exclusief overgenomen.' : 'Steam is afgesloten, maar de gamepad lijkt nog bezet. Probeer Opnieuw controleren.', r.released ? 'ok' : 'bad');
  } catch (e) { toast(e.message, 'bad'); }
  alertSig = '';
  refresh();
}
async function pollPad() {
  if ($('#alert').hidden || !S) return;
  try {
    const st = await api('/api/state');
    S.pad = st.pad; S.steam = st.steam; S.errors = st.errors;
    renderStatus(); renderCal();
  } catch (e) { /* volgende ronde */ }
}
setInterval(pollPad, 3000);
async function reconnect() {
  try { await api('/api/connect', {}); toast('Gamepad exclusief verbonden.', 'ok'); } catch (e) { toast(e.message, 'bad'); }
  refresh();
}
let quitPending = false;
async function requestQuit() {
  if (quitPending) return;
  quitPending = true;
  try {
    await api('/api/quit', {});
    document.body.textContent = 'Het script sluit af. Je kunt dit tabblad sluiten.';
  } catch (e) {
    quitPending = false;
    toast('Afsluiten mislukt: ' + e.message + '. Gebruik zo nodig Ctrl+C in Konsole.', 'bad');
  }
}
async function quit() {
  if (!await confirmBox('Afsluiten', 'Het programma stopt. Een lopende calibratie wordt geannuleerd.', 'Afsluiten', false)) return;
  await requestQuit();
}
window.addEventListener('keydown', e => {
  if (e.key !== 'F8' || !e.ctrlKey || !e.shiftKey || e.altKey || e.metaKey || e.isComposing) return;
  e.preventDefault();
  if (!e.repeat) void requestQuit();
}, true);

/* ---------- scherm Live ---------- */
(function () {
  const host = $('#tab-live');
  const grid = h('div', {class: 'plots'});
  host.append(
    h('h2', {}, 'Live'),
    h('p', {class: 'lede'}, 'Beide sticks in real time. De gekleurde vlek toont het bereik dat je hebt gehaald; een dikke rand betekent dat die richting 100% haalt.'),
    grid,
    h('div', {class: 'bar'}, h('button', {class: 'btn', onclick: () => plots.forEach(p => p.clear())}, 'Bereik wissen')));
  addPlots(grid, false);
})();

/* ---------- scherm Calibreren ---------- */
const cal = {};
(function () {
  const host = $('#tab-cal');
  cal.start = h('div', {class: 'panel'},
    h('h3', {}, 'Begeleide calibratie'),
    h('p', {class: 'lede'}, 'Eerst wordt het midden van de sticks ingesteld, daarna het bereik. Voor je begint wordt automatisch een back-up gemaakt; je kunt altijd terug naar de oude waarden.'),
    h('div', {class: 'opts'},
      h('label', {}, h('input', {type: 'radio', name: 'stick', value: 'both', checked: true}), 'Beide sticks'),
      h('label', {}, h('input', {type: 'radio', name: 'stick', value: 'left'}), 'Alleen de linker stick'),
      h('label', {}, h('input', {type: 'radio', name: 'stick', value: 'right'}), 'Alleen de rechter stick'),
      h('label', {}, h('input', {type: 'checkbox', id: 'opt-range', checked: true}), 'Ook het bereik meten (aanbevolen)')),
    h('p', {class: 'ext', id: 'cal-why'}),
    h('button', {class: 'btn primary', id: 'cal-go', onclick: startCal}, 'Calibratie starten'));
  cal.steps = h('ol', {class: 'steps'});
  cal.msg = h('p', {class: 'msg'});
  cal.actions = h('div', {class: 'bar', style: 'margin:0 0 14px'});
  cal.fill = h('i'); cal.meter = h('div', {class: 'meter', hidden: true}, cal.fill);
  cal.ext = h('p', {class: 'ext'});
  cal.log = h('pre', {class: 'log'});
  cal.result = h('div');
  cal.run = h('div', {class: 'panel'}, cal.steps, cal.msg, cal.actions, cal.meter, cal.ext, cal.result, cal.log);
  const minis = h('div', {class: 'plots', style: 'gap:16px'});
  host.append(h('h2', {}, 'Calibreren'), h('div', {class: 'grid2'}, h('div', {}, cal.start, cal.run), minis));
  addPlots(minis, true);
  cal.sig = {};
})();
async function startCal() {
  const stick = document.querySelector('input[name=stick]:checked').value;
  try { await api('/api/calibrate/start', {stick, range: $('#opt-range').checked}); } catch (e) { toast(e.message, 'bad'); }
}
const post = (p, b) => api(p, b || {}).catch(e => toast(e.message, 'bad'));

function renderCal() {
  if (!S || !W) return;
  const idle = W.status === 'idle';
  cal.start.hidden = !idle; cal.run.hidden = idle;
  const why = !S.mcu ? 'Geen verbinding met de controller.' : !S.pad ? 'Geen gamepad verbonden; die is nodig om de sticks te meten.' :
    !S.mcu.guided ? 'De begeleide calibratie is alleen voor de originele ROG Ally.' : '';
  $('#cal-why').textContent = why; $('#cal-go').disabled = !!why || S.busy;
  if (idle) return;
  const run = W.status === 'running';
  const sg = W.steps.join('|') + W.step + run;
  if (cal.sig.steps !== sg) {
    cal.sig.steps = sg; cal.steps.textContent = '';
    W.steps.forEach((s, i) => cal.steps.append(h('li', {class: i + 1 < W.step || !run && W.status === 'done' ? 'past' : i + 1 === W.step ? 'now' : ''}, (i + 1) + ' ' + s)));
  }
  const p = W.prompt;
  const msg = p ? p.text : W.sweep ? 'Draai de sticks langzaam en volledig langs de rand.' : run ? 'Bezig met meten en instellen...' :
    W.status === 'done' ? (W.kept ? 'Klaar. De nieuwe waarden staan in de controller en blijven na een herstart behouden.' : 'De oorspronkelijke waarden zijn teruggezet.') :
    W.status === 'cancelled' ? 'Geannuleerd. De oorspronkelijke waarden zijn teruggezet.' : 'Er ging iets mis: ' + (W.error || 'onbekende fout');
  cal.msg.textContent = msg;
  const ag = W.status + '|' + (p ? p.kind + p.text : '');
  if (cal.sig.act !== ag) {
    cal.sig.act = ag; cal.actions.textContent = '';
    if (p && p.kind === 'wait') cal.actions.append(h('button', {class: 'btn primary', onclick: () => post('/api/calibrate/continue')}, 'Doorgaan'));
    if (p && p.kind === 'ask') cal.actions.append(h('button', {class: 'btn primary', onclick: () => post('/api/calibrate/answer', {yes: true})}, 'Ja, behouden'), h('button', {class: 'btn', onclick: () => post('/api/calibrate/answer', {yes: false})}, 'Nee, terugzetten'));
    if (run) cal.actions.append(h('button', {class: 'btn danger', onclick: () => post('/api/calibrate/cancel')}, 'Annuleren'));
    if (!run) cal.actions.append(h('button', {class: 'btn', onclick: () => post('/api/calibrate/clear')}, 'Terug naar start'));
  }
  const sw = W.sweep;
  cal.meter.hidden = !sw; cal.ext.hidden = !sw;
  if (sw) {
    cal.fill.style.width = Math.max(0, Math.min(100, 100 * (1 - sw.left / sw.total))) + '%';
    const e = sw.ext;
    cal.ext.textContent = 'Nog ' + Math.ceil(sw.left) + ' s.  Links X ' + pct(e.left['x-']) + ' / ' + pct(e.left['x+']) + '  Y ' + pct(e.left['y-']) + ' / ' + pct(e.left['y+']) +
      '   Rechts X ' + pct(e.right['x-']) + ' / ' + pct(e.right['x+']) + '  Y ' + pct(e.right['y-']) + ' / ' + pct(e.right['y+']);
  }
  const text = W.log.join('\n').replace(/(\d)\.(\d)/g, '$1,$2');
  if (cal.log.textContent !== text) { cal.log.textContent = text; cal.log.scrollTop = cal.log.scrollHeight; }
  const rg = W.status + JSON.stringify(W.tables);
  if (cal.sig.res !== rg) {
    cal.sig.res = rg; cal.result.textContent = '';
    if (W.tables.before && W.tables.after && !run) {
      const a = rows(W.tables.before, true), b = rows(W.tables.after, true);
      cal.result.append(h('h3', {style: 'margin:18px 0 8px'}, 'Voor en na'), h('table', {class: 'cmp'},
        h('thead', {}, h('tr', {}, h('th', {}, 'Waarde'), h('th', {class: 'n'}, 'Voor'), h('th', {class: 'n'}, 'Na'), h('th', {}, ''))),
        h('tbody', {}, a.map((r, i) => h('tr', {class: r[1] !== b[i][1] ? 'diff' : ''}, h('td', {}, r[0]), h('td', {class: 'n'}, String(r[1])), h('td', {class: 'n'}, String(b[i][1])), h('td', {}, r[1] !== b[i][1] ? 'gewijzigd' : ''))))));
    }
  }
}

/* ---------- scherm Back-ups ---------- */
(function () {
  $('#tab-bak').append(h('h2', {}, 'Back-ups'),
    h('p', {class: 'lede'}, 'Voor elke wijziging wordt automatisch een back-up gemaakt. Kies er een om te vergelijken met wat er nu in de controller staat, en zet hem desgewenst terug.'),
    h('div', {id: 'bak-body'}));
})();
function renderBak() {
  const host = $('#bak-body'); host.textContent = '';
  if (!S) return;
  const busy = S.busy, disabled = busy || !S.mcu;
  const list = h('div', {class: 'blist'});
  if (!S.backups.length) list.append(h('p', {class: 'lede'}, 'Er zijn nog geen back-ups. Maak er een met de knop hieronder.'));
  const cur = rows(S.cal);
  for (const b of S.backups) {
    const n = rows(b.cal).filter((r, i) => cur[i] && r[1] !== cur[i][1]).length;
    list.append(h('button', {class: 'brow', 'aria-pressed': String(selected === b.name), onclick: () => { selected = b.name; renderBak(); }},
      h('b', {}, b.label), h('span', {}, when(b.time) + (S.cal ? (n ? ' - verschilt in ' + n + ' waarden' : ' - gelijk aan nu') : ''))));
  }
  const sel = S.backups.find(b => b.name === selected);
  const detail = h('div', {});
  if (!sel) {
    detail.append(h('div', {class: 'notice'}, h('p', {}, 'Kies links een back-up om te zien wat er verschilt met de huidige waarden.')));
  } else {
    const a = rows(sel.cal), c = rows(S.cal), diffs = a.filter((r, i) => c[i] && r[1] !== c[i][1]).length;
    detail.append(
      h('h3', {style: 'margin-bottom:4px'}, sel.label),
      h('p', {class: 'lede', style: 'margin-bottom:12px'}, when(sel.time) + (diffs ? '. ' + diffs + ' waarden verschillen van nu.' : '. Gelijk aan de huidige waarden.')),
      h('div', {class: 'bar', style: 'margin:0 0 16px'}, h('button', {class: 'btn primary', disabled, onclick: () => restore(sel)}, 'Deze back-up terugzetten')),
      h('table', {class: 'cmp'},
        h('thead', {}, h('tr', {}, h('th', {}, 'Waarde'), h('th', {class: 'n'}, 'In back-up'), h('th', {class: 'n'}, 'Nu'), h('th', {}, ''))),
        h('tbody', {}, a.map((r, i) => { const d = c[i] && r[1] !== c[i][1]; return h('tr', {class: d ? 'diff' : ''}, h('td', {}, r[0]), h('td', {class: 'n'}, String(r[1])), h('td', {class: 'n'}, c[i] ? String(c[i][1]) : '-'), h('td', {}, d ? 'wijkt af' : '')); }))));
  }
  host.append(h('div', {class: 'bak'}, h('div', {}, list,
    h('div', {class: 'bar'}, h('button', {class: 'btn', disabled, onclick: makeBackup}, 'Nu een back-up maken'))), detail));
  host.append(h('div', {class: 'panel', style: 'margin-top:28px;max-width:720px'}, h('h3', {}, 'Fabrieksinstellingen'),
    h('p', {class: 'lede', style: 'margin:6px 0 0'}, 'Zet de calibratie terug naar de waarden uit de fabriek. De huidige waarden worden eerst als back-up bewaard.'),
    h('div', {class: 'bar'},
      h('button', {class: 'btn danger', disabled, onclick: () => factory('sticks')}, 'Alleen sticks'),
      h('button', {class: 'btn danger', disabled, onclick: () => factory('all')}, 'Sticks en triggers'))),
    h('p', {class: 'ext'}, 'Back-ups staan in ' + S.data_dir));
  if (busy) host.prepend(h('div', {class: 'notice'}, h('p', {}, 'Er loopt een calibratie. Terugzetten kan weer zodra die klaar of geannuleerd is.')));
}
async function makeBackup() {
  try { await api('/api/backup', {}); toast('Back-up gemaakt.', 'ok'); } catch (e) { toast(e.message, 'bad'); }
  refresh();
}
async function restore(b) {
  if (!await confirmBox('Back-up terugzetten', 'Alle calibratiewaarden (beide sticks en triggers) worden vervangen door die van "' + b.label + '" van ' + when(b.time) + '. De huidige waarden worden eerst als nieuwe back-up bewaard.', 'Terugzetten', false)) return;
  try {
    const r = await api('/api/restore', {name: b.name});
    toast(r.mismatch.length ? 'Teruggezet, maar de controle wijkt af: ' + r.mismatch.join('; ') : 'Back-up teruggezet en gecontroleerd: alle waarden komen overeen.', r.mismatch.length ? 'bad' : 'ok');
  } catch (e) { toast(e.message, 'bad'); }
  refresh();
}
async function factory(which) {
  const what = which === 'all' ? 'sticks en triggers' : 'beide sticks';
  if (!await confirmBox('Fabrieksinstellingen', 'De calibratie van ' + what + ' wordt teruggezet naar de fabriekswaarden. De huidige waarden worden eerst als back-up bewaard.', 'Terugzetten', true)) return;
  try { await api('/api/reset', {which}); toast('Fabrieksinstellingen hersteld.', 'ok'); } catch (e) { toast(e.message, 'bad'); }
  refresh();
}

/* ---------- opstarten ---------- */
let refreshing = false, refreshAgain = false;
async function refresh() {
  if (refreshing) { refreshAgain = true; return; }
  refreshing = true;
  try { S = await api('/api/state'); } catch (e) { toast(e.message, 'bad'); return; } finally { refreshing = false; }
  W = S.wiz;
  renderStatus(); renderCal(); renderBak();
  if (refreshAgain) { refreshAgain = false; refresh(); }
}
function connectEvents() {
  const es = new EventSource('/api/events');
  es.addEventListener('live', e => {
    const d = JSON.parse(e.data);
    if (!d) { if (S && S.pad) refresh(); return; }
    if (S && !S.pad) refresh();
    for (const p of plots) if (p.side === 'left') p.push(d[0], d[1]); else p.push(d[2], d[3]);
  });
  es.addEventListener('wiz', e => {
    W = JSON.parse(e.data);
    if (S) S.wiz = W;
    if (prevStatus === 'running' && W.status !== 'running') refresh();
    if (prevStatus !== 'running' && W.status === 'running') { S && (S.busy = true); }
    if (W.sweep && !prevSweep) plots.forEach(p => p.clear());
    prevSweep = !!W.sweep;
    prevStatus = W.status;
    renderCal();
  });
}
refresh().then(() => { connectEvents(); requestAnimationFrame(frame); });
</script>
</body>
</html>
'''


# --------------------------------------------------------------------------
def build_parser():
    ap = argparse.ArgumentParser(
        description="Stickcalibratie voor ASUS ROG Ally via de controller-MCU. "
                    "Start met sudo. Zonder opdracht opent de GUI.")
    ap.add_argument("--hidraw", help="pad naar de Ally-config hidraw, bv. /dev/hidraw3")
    ap.add_argument("--input", help="pad naar de gamepad-evdev, bv. /dev/input/event5")
    ap.add_argument("--swap-xy", action="store_true",
                    help="X/Y-volgorde in het MCU-pakket omwisselen (alleen als assen verwisseld blijken)")
    ap.add_argument("--force", action="store_true", help="veiligheidscontroles overslaan")
    sub = ap.add_subparsers(dest="cmd")
    p = sub.add_parser("gui", help="GUI openen in de browser (standaard)")
    p.add_argument("--port", type=int, default=8765, help="lokale TCP-poort (standaard: 8765)")
    p.add_argument("--no-browser", action="store_true", help="browser niet automatisch openen")
    p.set_defaults(fn=cmd_gui)
    sub.add_parser("status", help="toon de huidige calibratie").set_defaults(fn=cmd_status)
    sub.add_parser("backup", help="sla de huidige calibratie op").set_defaults(fn=cmd_backup)
    sub.add_parser("backups", help="toon de beschikbare back-ups").set_defaults(fn=cmd_backups)
    sub.add_parser("live", help="toon stickstanden live").set_defaults(fn=cmd_live)
    p = sub.add_parser("calibrate", help="begeleide calibratie")
    p.add_argument("--stick", choices=("left", "right", "both"), default="both")
    p.add_argument("--no-range", action="store_true", help="alleen het midden calibreren")
    p.set_defaults(fn=cmd_calibrate)
    p = sub.add_parser("restore", help="back-up terugzetten (bestandsnaam of pad)")
    p.add_argument("file")
    p.set_defaults(fn=cmd_restore)
    p = sub.add_parser("reset", help="fabriekswaarden terugzetten")
    p.add_argument("--axis", default="sticks",
                   choices=("sticks", "all", "left", "right", "trig_left", "trig_right"))
    p.set_defaults(fn=cmd_reset)
    p = sub.add_parser("set", help="waarden handmatig schrijven")
    p.add_argument("--stick", choices=("left", "right"), required=True)
    p.add_argument("--x", nargs=3, type=int, metavar=("STABLE", "MIN", "MAX"))
    p.add_argument("--y", nargs=3, type=int, metavar=("STABLE", "MIN", "MAX"))
    p.set_defaults(fn=cmd_set)
    return ap


def main():
    args = build_parser().parse_args()
    if os.geteuid() != 0:
        sys.exit("Start met sudo:  sudo python3 %s %s" % (sys.argv[0], args.cmd or ""))
    fn = getattr(args, "fn", None) or cmd_gui
    try:
        fn(args)
    except KeyboardInterrupt:
        print("\nAfgebroken.")
    except (OSError, RuntimeError, ValueError) as exc:
        sys.exit("Fout: %s" % exc)


if __name__ == "__main__":
    main()
