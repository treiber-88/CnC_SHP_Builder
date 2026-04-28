#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
CnC Asset Creator for OpenRA
Create SHPs, Voxels, and UIbits — comprehensive image editor with
palette support, background removal, 360° selection rotation, UIbit
templates, image mixing, and SHP export.
"""

import sys, os, struct, math, json, copy, io
from collections import deque
import tkinter as tk
from tkinter import ttk, filedialog, messagebox, simpledialog

# ── PIL check ─────────────────────────────────────────────────────────────────
try:
    from PIL import Image, ImageTk, ImageDraw, ImageFilter, ImageEnhance, ImageOps, ImageChops
    PIL_OK = True
except ImportError:
    print("Error: Pillow required.  Run: pip install Pillow")
    sys.exit(1)

# ── optional system clipboard ──────────────────────────────────────────────────
try:
    from PIL import ImageGrab
    IMAGEGRAB_OK = True
except Exception:
    IMAGEGRAB_OK = False

# ═════════════════════════════════════════════════════════════════════════════
#  PALETTE MANAGEMENT
# ═════════════════════════════════════════════════════════════════════════════

_PAL_BASE = r'C:\Program Files\CnCTools\OS SHP Builder\Palettes'
_PAL_BASE2 = r'C:\Program Files (x86)\CnCTools\OS SHP Builder\Palettes'

def _pal_dir():
    for d in (_PAL_BASE, _PAL_BASE2):
        if os.path.isdir(d):
            return d
    return None

def _load_pal_file(rel_path):
    d = _pal_dir()
    if d:
        path = os.path.join(d, rel_path)
        try:
            with open(path, 'rb') as f:
                data = f.read()
            if len(data) >= 768:
                return [(min(255, data[i*3]*4),
                         min(255, data[i*3+1]*4),
                         min(255, data[i*3+2]*4))
                        for i in range(256)]
        except FileNotFoundError:
            pass
    return None

def _lerp(c1, c2, t):
    return tuple(int(a + (b-a)*t) for a, b in zip(c1, c2))

def _gradient(colors, n):
    out = []
    for i in range(n):
        t = i / max(n-1, 1) * (len(colors)-1)
        idx = min(int(t), len(colors)-2)
        out.append(_lerp(colors[idx], colors[idx+1], t-idx))
    return out

def _fallback_pal(hues):
    """Generate a 256-color fallback palette with thematic hues."""
    pal = [(0,0,0)]  # index 0 = transparent
    bands = [
        [(8,6,4),(28,22,14),(48,36,22)],
        [(180,0,0),(220,80,80),(255,160,160)],    # remap 16-31
        [(60,60,65),(100,100,108),(160,160,168)], # grays
        [(200,155,0),(240,210,80),(255,240,120)], # yellows
        [(100,0,0),(200,50,50),(240,100,100)],    # reds
        [(15,60,10),(50,120,30),(90,180,60)],     # greens
        hues[0], hues[1], hues[2], hues[3],
        hues[4], hues[5], hues[6], hues[7],
        [(180,185,200),(220,222,230),(255,255,255)],
        [(80,40,0),(180,110,50),(240,170,80)],
    ]
    for band in bands:
        seg = _gradient(band, 16)
        pal.extend(seg)
    while len(pal) < 256:
        pal.append((128,128,128))
    return pal[:256]

_TD_HUES = [
    [(100,80,55),(200,170,130),(240,215,175)],   # dirt/tan
    [(120,110,95),(180,168,148),(220,210,190)],  # concrete
    [(0,0,100),(40,80,200),(80,140,255)],         # blues
    [(40,50,10),(110,140,50),(170,210,90)],       # olive
    [(60,35,15),(160,110,65),(220,165,105)],      # brown
    [(50,0,70),(150,60,190),(210,110,250)],       # purple
    [(0,70,70),(60,180,180),(100,230,230)],       # aqua
    [(120,50,0),(240,130,20),(255,200,80)],       # orange
]
_RA1_HUES = _TD_HUES[:4] + [
    [(80,80,90),(140,140,155),(200,200,210)],
    [(0,40,130),(50,110,230),(110,170,255)],
    [(0,70,70),(60,180,180),(100,230,230)],
    [(140,50,0),(240,130,30),(255,210,80)],
]
_TS_HUES = [
    [(40,55,80),(100,130,175),(160,190,230)],    # steel blue
    [(30,40,55),(90,110,140),(150,170,200)],      # dark steel
    [(0,0,80),(30,70,200),(70,130,255)],          # deep blue
    [(25,40,55),(90,120,150),(160,185,210)],
    [(80,50,20),(200,140,80),(255,200,120)],      # fire
    [(40,20,70),(140,80,220),(200,130,255)],      # purple
    [(0,90,90),(50,210,210),(80,240,240)],        # cyan
    [(140,100,0),(255,200,50),(255,240,120)],     # yellow
]
_RA2_HUES = [
    [(100,100,112),(180,180,192),(230,230,238)],  # concrete
    [(140,130,105),(210,200,165),(245,235,200)],  # sand
    [(0,0,140),(60,110,240),(100,160,255)],        # blue
    [(15,80,10),(80,175,45),(130,230,85)],         # grass
    [(90,55,20),(185,130,70),(240,185,115)],       # brown
    [(0,75,120),(50,170,225),(80,215,255)],        # water
    [(140,75,0),(255,175,55),(255,220,100)],       # orange
    [(70,0,110),(195,75,240),(250,130,255)],       # purple
]
_YR_HUES = list(_RA2_HUES)
_YR_HUES[1] = [(90,0,140),(190,65,235),(255,120,255)]  # Yuri purple

def _build_palettes():
    td  = _load_pal_file(r'TD\temperat.pal')  or _fallback_pal(_TD_HUES)
    ra1 = _load_pal_file(r'RA1\temperat.pal') or _fallback_pal(_RA1_HUES)
    ts  = _load_pal_file(r'TS\unittem.pal')   or _fallback_pal(_TS_HUES)
    ra2 = _load_pal_file(r'RA2\unittem.pal')  or _fallback_pal(_RA2_HUES)
    yr  = _load_pal_file(r'YR\unitdes.pal')   or _fallback_pal(_YR_HUES)
    return {
        "Tiberian Dawn":  td,
        "Red Alert 1":    ra1,
        "Tiberian Sun":   ts,
        "Red Alert 2":    ra2,
        "Yuri's Revenge": yr,
    }

PALETTES     = _build_palettes()
PALETTE_NAMES = list(PALETTES.keys())
REMAP_START  = 80
REMAP_END    = 96

def load_custom_pal(path):
    """Load a .pal file and return a 256-entry RGB list."""
    try:
        with open(path, 'rb') as f:
            data = f.read()
        if len(data) >= 768:
            return [(min(255, data[i*3]*4),
                     min(255, data[i*3+1]*4),
                     min(255, data[i*3+2]*4))
                    for i in range(256)]
    except Exception:
        pass
    return None

def nearest_palette_color(r, g, b, palette):
    """Return the index of the nearest color in the palette (skip index 0)."""
    best_idx, best_dist = 1, float('inf')
    for i, (pr, pg, pb) in enumerate(palette):
        if i == 0:
            continue
        d = (r-pr)**2 + (g-pg)**2 + (b-pb)**2
        if d < best_dist:
            best_dist, best_idx = d, i
    return best_idx

def rgba_to_palette_indices(img_rgba, palette):
    """Convert RGBA PIL Image to list of palette indices."""
    pix = img_rgba.convert('RGBA').load()
    w, h = img_rgba.size
    result = []
    for row in range(h):
        for col in range(w):
            r, g, b, a = pix[col, row]
            if a < 128:
                result.append(0)
            else:
                result.append(nearest_palette_color(r, g, b, palette))
    return result

def palette_indices_to_rgba(indices, palette, width, height):
    """Convert palette index list back to RGBA PIL Image."""
    img = Image.new('RGBA', (width, height), (0,0,0,0))
    pix = img.load()
    for row in range(height):
        for col in range(width):
            idx = indices[row * width + col]
            if idx == 0:
                pix[col, row] = (0, 0, 0, 0)
            else:
                r, g, b = palette[idx]
                pix[col, row] = (r, g, b, 255)
    return img

# ═════════════════════════════════════════════════════════════════════════════
#  SHP FORMAT  (TD/RA1 OpenRA-compatible)
# ═════════════════════════════════════════════════════════════════════════════

def write_shp(path, frames_indices, frame_w, frame_h):
    """Write palette-indexed frames as SHP(TD) file for OpenRA.

    OpenRA determines each frame's size from the difference between
    consecutive offsets, so no per-frame block header is needed (and
    that header was what previously overflowed on frames > 65535 bytes).
    """
    n = len(frames_indices)
    # File header: 6 bytes.  Frame-offset table: (n+1) × 8 bytes (sentinel included).
    data_start = 6 + (n + 1) * 8

    raw_blocks = []
    for indices in frames_indices:
        px = list(indices)[: frame_w * frame_h]
        while len(px) < frame_w * frame_h:
            px.append(0)
        raw_blocks.append(bytes(px))

    # Build offset table — each entry points to the start of raw pixel data.
    offsets = []
    off = data_start
    for blk in raw_blocks:
        offsets.append(off)
        off += len(blk)          # no block header; just raw pixels
    offsets.append(off)          # sentinel marks end of last frame
    file_size = off

    buf = bytearray()

    # 6-byte file header
    buf += struct.pack('<H', n)
    buf += struct.pack('<H', file_size & 0xFFFF)
    buf += struct.pack('<H', (file_size >> 16) & 0xFFFF)

    # Frame-offset entries (8 bytes each: uint32 offset, uint16 compression=0, uint16 ref=0)
    for o in offsets:
        buf += struct.pack('<IHH', o, 0, 0)

    # Raw pixel data — no block header, size is implied by offset differences
    for blk in raw_blocks:
        buf += blk

    with open(path, 'wb') as f:
        f.write(buf)

def read_shp(path):
    """Read SHP(TD) file. Returns (frames_rgba_list, width, height, palette_hint)."""
    with open(path, 'rb') as f:
        data = f.read()
    n_frames = struct.unpack_from('<H', data, 0)[0]
    if n_frames == 0 or n_frames > 4096:
        raise ValueError(f"Invalid SHP: {n_frames} frames")
    # Try to find width/height from first frame header at offset 6
    off0 = struct.unpack_from('<I', data, 6)[0]
    # The frame at off0: 2-byte compressed size, 2-byte raw size, then pixels
    frame_hdr_end = 6 + (n_frames+1)*8
    first_off = struct.unpack_from('<I', data, 6)[0]
    # We can't know width/height without more info; return raw pixel data
    # Just return raw pixel bytes per frame
    offsets = [struct.unpack_from('<I', data, 6 + i*8)[0] for i in range(n_frames+1)]
    frames_raw = []
    for i in range(n_frames):
        start = offsets[i]
        if start + 4 > len(data):
            break
        cs = struct.unpack_from('<H', data, start)[0]
        rs = struct.unpack_from('<H', data, start+2)[0]
        frames_raw.append(data[start+4:start+4+min(cs, len(data)-start-4)])
    return frames_raw, n_frames

# ═════════════════════════════════════════════════════════════════════════════
#  IMAGE UTILITIES
# ═════════════════════════════════════════════════════════════════════════════

def magic_wand(img, x, y, tolerance=30):
    """BFS flood-fill: select pixels connected to (x,y) within colour tolerance.
    Returns a set of (px, py) coordinates."""
    if not (0 <= x < img.width and 0 <= y < img.height):
        return set()
    img = img.convert('RGBA')
    pixels = img.load()
    tr, tg, tb = pixels[x, y][:3]
    t2 = tolerance * tolerance * 3  # compare squared distance to avoid sqrt
    selected = set()
    visited = set()
    q = deque([(x, y)])
    visited.add((x, y))
    w, h = img.size
    while q:
        px, py = q.popleft()
        r, g, b = pixels[px, py][:3]
        if (r-tr)**2 + (g-tg)**2 + (b-tb)**2 <= t2:
            selected.add((px, py))
            for nx, ny in ((px+1,py),(px-1,py),(px,py+1),(px,py-1)):
                if 0 <= nx < w and 0 <= ny < h and (nx, ny) not in visited:
                    visited.add((nx, ny))
                    q.append((nx, ny))
    return selected

def apply_bg_mask(img, mask):
    """Make every pixel in mask transparent on img (RGBA)."""
    result = img.convert('RGBA').copy()
    px = result.load()
    for cx, cy in mask:
        px[cx, cy] = (0, 0, 0, 0)
    return result

def auto_center(img, frame_w, frame_h):
    """Center the non-transparent content of img into a frame_w×frame_h canvas."""
    img = img.convert('RGBA')
    bbox = img.getbbox()
    if not bbox:
        return Image.new('RGBA', (frame_w, frame_h), (0,0,0,0))
    content = img.crop(bbox)
    # Scale down if content is bigger than frame
    if content.width > frame_w or content.height > frame_h:
        content.thumbnail((frame_w, frame_h), Image.LANCZOS)
    new_frame = Image.new('RGBA', (frame_w, frame_h), (0,0,0,0))
    px = (frame_w - content.width)  // 2
    py = (frame_h - content.height) // 2
    new_frame.paste(content, (px, py), content)
    return new_frame

def adjust_image(img, brightness=1.0, contrast=1.0, saturation=1.0, sharpness=1.0):
    """Apply PIL enhancers to RGBA image."""
    img = img.convert('RGBA')
    alpha = img.split()[3]
    rgb = img.convert('RGB')
    if brightness != 1.0:
        rgb = ImageEnhance.Brightness(rgb).enhance(brightness)
    if contrast != 1.0:
        rgb = ImageEnhance.Contrast(rgb).enhance(contrast)
    if saturation != 1.0:
        rgb = ImageEnhance.Color(rgb).enhance(saturation)
    if sharpness != 1.0:
        rgb = ImageEnhance.Sharpness(rgb).enhance(sharpness)
    rgb = rgb.convert('RGBA')
    rgb.putalpha(alpha)
    return rgb

def flood_fill_rgba(img, x, y, fill_color, tolerance=0):
    """Flood fill at (x, y) with fill_color (RGBA tuple)."""
    img = img.convert('RGBA')
    result = img.copy()
    px = result.load()
    target = px[x, y][:3]
    if target == fill_color[:3]:
        return result
    stack = [(x, y)]
    visited = set()
    while stack:
        cx, cy = stack.pop()
        if (cx, cy) in visited:
            continue
        if not (0 <= cx < img.width and 0 <= cy < img.height):
            continue
        visited.add((cx, cy))
        c = px[cx, cy][:3]
        dist = ((c[0]-target[0])**2 + (c[1]-target[1])**2 + (c[2]-target[2])**2)**0.5
        if dist <= tolerance:
            px[cx, cy] = fill_color
            stack += [(cx+1,cy),(cx-1,cy),(cx,cy+1),(cx,cy-1)]
    return result

def blend_images(img1, img2, mode='normal', alpha=0.5):
    """Blend two RGBA images. mode: normal, multiply, screen, overlay, add, difference"""
    img1 = img1.convert('RGBA').resize((max(img1.width, img2.width), max(img1.height, img2.height)), Image.LANCZOS)
    img2 = img2.convert('RGBA').resize(img1.size, Image.LANCZOS)
    if mode == 'normal':
        return Image.blend(img1, img2, alpha)
    elif mode == 'multiply':
        r = ImageChops.multiply(img1.convert('RGB'), img2.convert('RGB')).convert('RGBA')
        return Image.blend(img1, r, alpha)
    elif mode == 'screen':
        r = ImageChops.screen(img1.convert('RGB'), img2.convert('RGB')).convert('RGBA')
        return Image.blend(img1, r, alpha)
    elif mode == 'add':
        r = ImageChops.add(img1.convert('RGB'), img2.convert('RGB')).convert('RGBA')
        return Image.blend(img1, r, alpha)
    elif mode == 'difference':
        r = ImageChops.difference(img1.convert('RGB'), img2.convert('RGB')).convert('RGBA')
        return Image.blend(img1, r, alpha)
    elif mode == 'overlay':
        r1 = img1.convert('RGB')
        r2 = img2.convert('RGB')
        mul = ImageChops.multiply(r1, r2)
        scr = ImageChops.screen(r1, r2)
        data1 = list(r1.getdata())
        datam = list(mul.getdata())
        datas = list(scr.getdata())
        out = [(datas[i] if data1[i][0] > 127 else datam[i]) for i in range(len(data1))]
        ov = Image.new('RGB', r1.size)
        ov.putdata(out)
        return Image.blend(img1, ov.convert('RGBA'), alpha)
    return Image.blend(img1, img2, alpha)

def make_checker(w, h, cell=8):
    """Create a checker-pattern background image."""
    img = Image.new('RGB', (w, h))
    px = img.load()
    for y in range(h):
        for x in range(w):
            on = ((x // cell) + (y // cell)) % 2 == 0
            px[x, y] = (200, 200, 200) if on else (140, 140, 140)
    return img

def composite_on_checker(img_rgba, cell=8):
    """Composite an RGBA image over a checker background for display."""
    chk = make_checker(img_rgba.width, img_rgba.height, cell)
    chk = chk.convert('RGBA')
    chk.paste(img_rgba, (0, 0), img_rgba)
    return chk.convert('RGB')

# ═════════════════════════════════════════════════════════════════════════════
#  UIBIT TEMPLATES
# ═════════════════════════════════════════════════════════════════════════════

UIBIT_TYPES = {
    # name: (width, height, frames, description, instructions)
    "Cameo / Unit Icon":        (64, 48,  1,  "Unit or building icon for sidebar",
                                 "Crop the main subject centered on 64×48. Keep background at index 0 or dark."),
    "Faction Flag":             (32, 20,  1,  "Small faction banner icon",
                                 "Keep flag design within 32×20. Transparent border is fine."),
    "Faction Flag (large)":     (64, 40,  1,  "Large faction banner",
                                 "64×40 flag image."),
    "Sidebar Panel":            (80, 600, 1,  "Left/right sidebar background",
                                 "80 px wide, 600 px tall. The sidebar scrolls; tile vertically if needed."),
    "Sidebar Panel (HD)":       (160, 600, 1, "High-res sidebar (2× scale)",
                                 "160 px wide, 600 px tall."),
    "Power Bar Frame":          (10, 128, 8,  "Power bar animation (8 frames)",
                                 "10×128 per frame, 8 frames for the power level animation."),
    "Radar / Minimap BG":       (176, 136, 1, "Radar background panel",
                                 "176×136. The minimap is composited over this at runtime."),
    "Button (normal/hover)":    (36, 22,  2,  "Two-frame button: normal then hover",
                                 "Frame 0 = normal state, Frame 1 = hover/active state."),
    "Alert Icon":               (24, 24,  1,  "Small warning/alert icon",
                                 "24×24 icon, transparent background."),
    "Cursor":                   (32, 32,  1,  "Mouse cursor image",
                                 "32×32. Hot-spot is typically top-left (0,0)."),
    "Loading Bar":              (380, 14, 1,  "Progress/loading bar fill",
                                 "380×14 bar image."),
    "Mission Briefing BG":      (620, 480, 1, "Mission briefing screen background",
                                 "620×480 full-screen background image."),
}

def generate_uibit_canvas(uibit_type, source_img=None):
    """
    Return a PIL RGBA image sized correctly for the given UIbit type.
    If source_img is provided it is scaled/centered into the template.
    """
    w, h, frames, desc, inst = UIBIT_TYPES[uibit_type]
    canvas = Image.new('RGBA', (w, h), (0, 0, 0, 0))
    if source_img:
        src = source_img.convert('RGBA')
        src.thumbnail((w, h), Image.LANCZOS)
        ox = (w - src.width) // 2
        oy = (h - src.height) // 2
        canvas.paste(src, (ox, oy), src)
    return canvas

# ═════════════════════════════════════════════════════════════════════════════
#  RGBA CANVAS WIDGET
# ═════════════════════════════════════════════════════════════════════════════

ZOOM_LEVELS = [1, 2, 3, 4, 6, 8, 12, 16]

class FloatSel:
    """A floating (lifted) selection that can be moved and rotated."""
    def __init__(self, img, x, y):
        self.original = img.convert('RGBA')
        self.x = x
        self.y = y
        self._angle = 0.0
        self._rendered = self.original.copy()

    @property
    def angle(self):
        return self._angle

    @angle.setter
    def angle(self, val):
        self._angle = val % 360
        self._rendered = self.original.rotate(-val, expand=True, resample=Image.BILINEAR)

    @property
    def image(self):
        return self._rendered

    @property
    def width(self):
        return self._rendered.width

    @property
    def height(self):
        return self._rendered.height

    def center(self):
        cx = self.original.width  / 2
        cy = self.original.height / 2
        rad = math.radians(self._angle)
        rcx = cx*math.cos(rad) + cy*math.sin(rad)
        rcy =-cx*math.sin(rad) + cy*math.cos(rad)
        offset_x = rcx - self._rendered.width  / 2
        offset_y = rcy - self._rendered.height / 2
        return (self.x - offset_x, self.y - offset_y)


class RGBACanvas(tk.Canvas):
    """
    A zoomable, scrollable RGBA image editor canvas.
    Supports: brush, eraser, fill, eyedropper, magic-wand BG removal,
    rectangle select with move + 360° rotation, copy/paste.
    """

    def __init__(self, parent, status_var, **kwargs):
        super().__init__(parent, bg='#1a1a2e', cursor='crosshair',
                         highlightthickness=0, **kwargs)

        self.status_var = status_var
        self.zoom = 4
        self._photo  = None   # PhotoImage reference
        self._checker_photo = None

        # ── image state ───────────────────────────────────────────────────
        self.frames  = [Image.new('RGBA', (64, 64), (0,0,0,0))]
        self.frame_idx = 0

        # ── tool state ────────────────────────────────────────────────────
        self.tool        = 'brush'
        self.brush_color = (0, 0, 0, 255)
        self.brush_size  = 1
        self.tolerance   = 30
        self._drawing    = False
        self._last_px    = None

        # ── selection state ───────────────────────────────────────────────
        self.sel_rect       = None   # (x1,y1,x2,y2) in image coords (inclusive)
        self._sel_start     = None
        self._float         = None   # FloatSel | None
        self._move_mode     = False
        self._move_off      = (0, 0)
        self._rot_mode      = False
        self._rot_start_angle = 0.0
        # Drag-select: True when press was inside an existing non-float selection
        # — we don't lift until the user actually starts dragging (cleaner UX).
        self._press_in_sel  = False
        self._press_img_pos = (0, 0)

        # ── undo ──────────────────────────────────────────────────────────
        self._undo_stack: list = []   # list of (frame_idx, PIL.Image) snapshots
        self._undo_max = 40

        # ── background removal mask ───────────────────────────────────────
        self.bg_mask: set = set()  # accumulated pixels to remove

        # ── clipboard ─────────────────────────────────────────────────────
        self.clipboard = None     # PIL RGBA Image

        # ── callbacks ─────────────────────────────────────────────────────
        self.on_color_pick   = None   # called with (r,g,b,a)
        self.on_frame_change = None   # called after image edit

        self._bind_events()

    # ─ image access ─────────────────────────────────────────────────────────

    @property
    def img(self):
        return self.frames[self.frame_idx]

    @img.setter
    def img(self, val):
        self.frames[self.frame_idx] = val

    def new_image(self, w, h, frames=1, fill=(0,0,0,0)):
        self._float = None
        self.sel_rect = None
        self.frames = [Image.new('RGBA', (w, h), fill) for _ in range(frames)]
        self.frame_idx = 0
        self.refresh()

    def set_frame(self, idx):
        if self._float:
            self._stamp()
        self.bg_mask = set()
        self.frame_idx = max(0, min(idx, len(self.frames)-1))
        self.refresh()

    def add_frame(self, copy_current=False):
        if copy_current:
            self.frames.insert(self.frame_idx+1, self.img.copy())
        else:
            w, h = self.img.size
            self.frames.insert(self.frame_idx+1, Image.new('RGBA', (w,h), (0,0,0,0)))
        self.frame_idx += 1
        self.refresh()

    def delete_frame(self):
        if len(self.frames) <= 1:
            return
        self.frames.pop(self.frame_idx)
        self.frame_idx = min(self.frame_idx, len(self.frames)-1)
        self.refresh()

    def load_image(self, path):
        img = Image.open(path).convert('RGBA')
        self.frames = [img]
        self.frame_idx = 0
        self._float = None
        self.sel_rect = None
        self.refresh()

    def import_image_to_frame(self, path):
        """Replace current frame with imported image, resized if needed."""
        img = Image.open(path).convert('RGBA')
        w, h = self.img.size
        img.thumbnail((w, h), Image.LANCZOS)
        new_frame = Image.new('RGBA', (w, h), (0,0,0,0))
        ox = (w - img.width) // 2
        oy = (h - img.height) // 2
        new_frame.paste(img, (ox, oy), img)
        self.img = new_frame
        self.refresh()

    # ─ display ──────────────────────────────────────────────────────────────

    def refresh(self):
        """Redraw the canvas from the current PIL image."""
        img = self.img.copy()
        if self._float:
            f = self._float
            composite = Image.new('RGBA', img.size, (0,0,0,0))
            try:
                composite.paste(f.image, (int(f.x), int(f.y)), f.image)
            except Exception:
                pass
            img = Image.alpha_composite(img, composite)

        # BG mask overlay: semi-transparent red at image resolution, scale up
        if self.bg_mask:
            overlay = Image.new('RGBA', img.size, (0,0,0,0))
            opx = overlay.load()
            for mx, my in self.bg_mask:
                if 0 <= mx < img.width and 0 <= my < img.height:
                    opx[mx, my] = (255, 40, 40, 140)
            img_disp = Image.alpha_composite(img.convert('RGBA'), overlay)
        else:
            img_disp = img

        display = composite_on_checker(img_disp, max(1, 8 // max(1, self.zoom)))
        w2 = img.width  * self.zoom
        h2 = img.height * self.zoom
        display = display.resize((w2, h2), Image.NEAREST)

        if self.sel_rect and not self._rot_mode:
            self._draw_sel_overlay(display)

        self._photo = ImageTk.PhotoImage(display)
        self.delete('all')
        self.create_image(0, 0, anchor='nw', image=self._photo)
        self.config(scrollregion=(0, 0, w2, h2))

        # Draw rotation handle if floating selection active
        if self._float:
            self._draw_rot_handle()

        # BG mask pixel count in status bar when wand is active
        if self.bg_mask and self.tool == 'magic_wand':
            self.status_var.set(
                f'{len(self.bg_mask)} px selected — click more to add | Apply BG to remove | Clear BG to reset')

        self._notify_frame_change()

    def _draw_sel_overlay(self, display_img):
        """Draw dashed selection rectangle onto the display PIL image."""
        if not self.sel_rect:
            return
        x1,y1,x2,y2 = self.sel_rect
        z = self.zoom
        draw = ImageDraw.Draw(display_img)
        rx1,ry1,rx2,ry2 = x1*z, y1*z, (x2+1)*z-1, (y2+1)*z-1
        for dash in range(0, rx2-rx1, 6):
            draw.line([(rx1+dash, ry1), (min(rx1+dash+3, rx2), ry1)], fill=(255,255,0), width=1)
            draw.line([(rx1+dash, ry2), (min(rx1+dash+3, rx2), ry2)], fill=(255,255,0), width=1)
        for dash in range(0, ry2-ry1, 6):
            draw.line([(rx1, ry1+dash), (rx1, min(ry1+dash+3, ry2))], fill=(255,255,0), width=1)
            draw.line([(rx2, ry1+dash), (rx2, min(ry1+dash+3, ry2))], fill=(255,255,0), width=1)

    def _draw_rot_handle(self):
        """Draw the rotation handle circle above the floating selection."""
        if not self._float:
            return
        f = self._float
        z = self.zoom
        cx = int((f.x + f.width/2) * z)
        hy = int(f.y * z) - 20
        r = 7
        self.create_oval(cx-r, hy-r, cx+r, hy+r, outline='#00ffcc', fill='#003322', width=2, tags='rot_handle')
        self.create_line(cx, hy+r, cx, int(f.y*z), fill='#00ffcc', width=1, tags='rot_handle')
        # Angle readout
        self.create_text(cx+18, hy, text=f'{self._float.angle:.0f}°',
                         fill='#00ffcc', font=('Consolas', 8), tags='rot_handle')

    def _scr_to_img(self, ex, ey):
        """Convert canvas event coords → image pixel coords."""
        cx = self.canvasx(ex)
        cy = self.canvasy(ey)
        ix = int(cx / self.zoom)
        iy = int(cy / self.zoom)
        w, h = self.img.size
        ix = max(0, min(ix, w-1))
        iy = max(0, min(iy, h-1))
        return ix, iy

    def _scr_xy(self, ex, ey):
        return self.canvasx(ex), self.canvasy(ey)

    def _rot_handle_pos(self):
        if not self._float:
            return None, None
        f = self._float
        z = self.zoom
        cx = (f.x + f.width/2) * z
        hy = f.y * z - 20
        return cx, hy

    def _on_rot_handle(self, sx, sy):
        hx, hy = self._rot_handle_pos()
        if hx is None:
            return False
        return abs(sx - hx) < 12 and abs(sy - hy) < 12

    # ─ events ───────────────────────────────────────────────────────────────

    def _bind_events(self):
        self.bind('<Button-1>',        self._on_press)
        self.bind('<B1-Motion>',       self._on_drag)
        self.bind('<ButtonRelease-1>', self._on_release)
        self.bind('<Button-3>',        self._on_right)
        self.bind('<Motion>',          self._on_motion)

    # ─ undo ─────────────────────────────────────────────────────────────────

    def _push_undo(self):
        self._undo_stack.append((self.frame_idx, self.img.copy()))
        if len(self._undo_stack) > self._undo_max:
            self._undo_stack.pop(0)

    def undo(self):
        if not self._undo_stack:
            self.status_var.set('Nothing to undo')
            return
        fidx, snap = self._undo_stack.pop()
        while len(self.frames) <= fidx:
            self.frames.append(Image.new('RGBA', self.img.size, (0,0,0,0)))
        self.frames[fidx] = snap
        self.frame_idx = fidx
        self._float    = None
        self.sel_rect  = None
        self.bg_mask   = set()
        self._press_in_sel = False
        self.refresh()
        self.status_var.set(
            f'Undo — {len(self._undo_stack)} step(s) remaining')

    # ─ events ───────────────────────────────────────────────────────────────

    def _on_press(self, e):
        self._drawing = True
        sx, sy = self._scr_xy(e.x, e.y)
        ix, iy = self._scr_to_img(e.x, e.y)

        # ── Select tool ──────────────────────────────────────────────────
        if self.tool == 'select':
            # 1. Rotation handle on existing float?
            if self._float and self._on_rot_handle(sx, sy):
                self._rot_mode = True
                cx = self._float.x + self._float.original.width  / 2
                cy = self._float.y + self._float.original.height / 2
                self._rot_start_angle = (math.degrees(math.atan2(
                    sy/self.zoom - cy, sx/self.zoom - cx)) - self._float.angle) % 360
                return
            # 2. Dragging inside an existing float → move mode
            if self._float:
                fx, fy = int(self._float.x), int(self._float.y)
                if fx <= ix < fx + self._float.width and fy <= iy < fy + self._float.height:
                    self._move_mode = True
                    self._move_off  = (ix - fx, iy - fy)
                    return
                # Clicked outside float → stamp it, then fall through to new sel
                self._push_undo()
                self._stamp()
            # 3. Clicked inside an existing (non-floating) selection?
            #    Don't lift yet — wait to see whether the user drags (move) or clicks (new sel).
            if self.sel_rect:
                x1, y1, x2, y2 = self.sel_rect
                if x1 <= ix <= x2 and y1 <= iy <= y2:
                    self._press_in_sel  = True
                    self._press_img_pos = (ix, iy)
                    return
                self.sel_rect = None
            # 4. Start a fresh rubber-band selection
            self._press_in_sel = False
            self._sel_start    = (ix, iy)
            self.sel_rect      = (ix, iy, ix, iy)
            self.refresh()
            return

        # ── Painting tools ───────────────────────────────────────────────
        if self.tool == 'fill':
            self._push_undo()
            self.img = flood_fill_rgba(self.img, ix, iy, self.brush_color, self.tolerance)
            self.refresh()
            return

        if self.tool == 'eyedrop':
            px = self.img.convert('RGBA').load()
            c  = px[ix, iy]
            self.brush_color = c
            if self.on_color_pick:
                self.on_color_pick(*c)
            return

        if self.tool == 'magic_wand':
            new_pts = magic_wand(self.img, ix, iy, self.tolerance)
            self.bg_mask |= new_pts
            self.refresh()
            return

        if self.tool in ('brush', 'eraser', 'line', 'rect'):
            self._push_undo()
            self._last_px = (ix, iy)
            self._paint(ix, iy)
            self.refresh()

    def _on_drag(self, e):
        sx, sy = self._scr_xy(e.x, e.y)
        ix, iy = self._scr_to_img(e.x, e.y)

        # Rotation handle drag
        if self._rot_mode and self._float:
            cx = self._float.x + self._float.original.width  / 2
            cy = self._float.y + self._float.original.height / 2
            ang = math.degrees(math.atan2(sy/self.zoom - cy, sx/self.zoom - cx))
            self._float.angle = (ang - self._rot_start_angle) % 360
            self.status_var.set(f'Rotation: {self._float.angle:.1f}°')
            self.refresh()
            return

        if self.tool == 'select':
            # Moving an existing float
            if self._move_mode and self._float:
                self._float.x = ix - self._move_off[0]
                self._float.y = iy - self._move_off[1]
                self.refresh()
                return
            # The press was inside an existing selection — now that the user
            # is dragging, lift it and enter move mode.
            if self._press_in_sel and self.sel_rect:
                px0, py0 = self._press_img_pos
                x1, y1, x2, y2 = self.sel_rect
                self._press_in_sel = False
                self._push_undo()
                self._lift()
                self._move_mode = True
                self._move_off  = (px0 - x1, py0 - y1)
                self._float.x   = ix - self._move_off[0]
                self._float.y   = iy - self._move_off[1]
                self.refresh()
                return
            # Rubber-band drag
            if self._sel_start:
                x1, y1 = self._sel_start
                self.sel_rect = (min(x1,ix), min(y1,iy), max(x1,ix), max(y1,iy))
                self.refresh()
            return

        if self.tool in ('brush', 'eraser'):
            if (ix, iy) != self._last_px:
                self._paint_line(self._last_px, (ix, iy))
                self._last_px = (ix, iy)
                self.refresh()

    def _on_release(self, e):
        self._drawing  = False
        self._rot_mode = False
        self._move_mode = False
        # Pressed inside selection but didn't drag → just keep the selection as-is
        self._press_in_sel = False
        if self.tool in ('brush', 'eraser', 'fill', 'magic_wand', 'line', 'rect'):
            self.refresh()

    def _on_right(self, e):
        ix, iy = self._scr_to_img(e.x, e.y)
        px = self.img.convert('RGBA').load()
        c = px[ix, iy]
        self.brush_color = c
        if self.on_color_pick:
            self.on_color_pick(*c)

    def _on_motion(self, e):
        ix, iy = self._scr_to_img(e.x, e.y)
        try:
            px = self.img.convert('RGBA').load()
            c = px[ix, iy]
            self.status_var.set(f'({ix},{iy})  RGBA({c[0]},{c[1]},{c[2]},{c[3]})')
        except Exception:
            pass

    # ─ painting ─────────────────────────────────────────────────────────────

    def _paint(self, x, y):
        draw = ImageDraw.Draw(self.img)
        color = (0,0,0,0) if self.tool == 'eraser' else self.brush_color
        r = max(0, self.brush_size - 1)
        if r == 0:
            draw.point((x, y), fill=color)
        else:
            draw.ellipse((x-r, y-r, x+r, y+r), fill=color)
        del draw

    def _paint_line(self, p1, p2):
        draw = ImageDraw.Draw(self.img)
        color = (0,0,0,0) if self.tool == 'eraser' else self.brush_color
        r = max(0, self.brush_size - 1)
        w = max(1, self.brush_size*2)
        draw.line([p1, p2], fill=color, width=w)
        del draw

    # ─ selection ops ────────────────────────────────────────────────────────

    def _lift(self):
        """Extract selected region into a FloatSel and clear it from img."""
        if not self.sel_rect:
            return
        x1,y1,x2,y2 = self.sel_rect
        region = self.img.crop((x1, y1, x2+1, y2+1))
        self._float = FloatSel(region, x1, y1)
        draw = ImageDraw.Draw(self.img)
        draw.rectangle((x1, y1, x2, y2), fill=(0,0,0,0))
        del draw

    def _stamp(self):
        """Paste floating selection back onto image."""
        if not self._float:
            return
        f = self._float
        composite = Image.new('RGBA', self.img.size, (0,0,0,0))
        try:
            composite.paste(f.image, (int(f.x), int(f.y)), f.image)
        except Exception:
            pass
        self.img = Image.alpha_composite(self.img, composite)
        self._float = None
        self.sel_rect = None

    def commit_selection(self):
        """Stamp floating sel and deselect."""
        self._stamp()
        self.sel_rect = None
        self.refresh()

    def cancel_selection(self):
        """Drop floating selection without stamping."""
        if self._float:
            # Restore original under the floated region
            orig = self._float.original
            x, y = int(self._float.x), int(self._float.y)
            # Re-paste the original (before lift) back
            composite = Image.new('RGBA', self.img.size, (0,0,0,0))
            composite.paste(orig, (x, y), orig)
            self.img = Image.alpha_composite(self.img, composite)
            self._float = None
        self.sel_rect = None
        self.refresh()

    def rotate_selection(self, angle_delta):
        """Rotate current floating selection by angle_delta degrees."""
        if not self._float:
            if self.sel_rect:
                self._lift()
            else:
                return
        self._float.angle = (self._float.angle + angle_delta) % 360
        self.refresh()

    def set_selection_angle(self, angle):
        if not self._float:
            if self.sel_rect:
                self._lift()
            else:
                return
        self._float.angle = angle % 360
        self.refresh()

    def flip_selection_h(self):
        if not self._float:
            if self.sel_rect:
                self._lift()
            else:
                self.img = ImageOps.mirror(self.img)
                self.refresh(); return
        self._float.original = ImageOps.mirror(self._float.original)
        self._float.angle = self._float.angle  # trigger re-render
        self.refresh()

    def flip_selection_v(self):
        if not self._float:
            if self.sel_rect:
                self._lift()
            else:
                self.img = ImageOps.flip(self.img)
                self.refresh(); return
        self._float.original = ImageOps.flip(self._float.original)
        self._float.angle = self._float.angle
        self.refresh()

    # ─ copy / paste ──────────────────────────────────────────────────────────

    def copy(self):
        if self._float:
            self.clipboard = self._float.image.copy()
        elif self.sel_rect:
            x1,y1,x2,y2 = self.sel_rect
            self.clipboard = self.img.crop((x1, y1, x2+1, y2+1))
        else:
            self.clipboard = self.img.copy()
        # Try system clipboard
        try:
            buf = io.BytesIO()
            self.clipboard.save(buf, 'PNG')
            # (system clipboard support varies; just keep internal)
        except Exception:
            pass
        self.status_var.set(f'Copied {self.clipboard.width}×{self.clipboard.height}')

    def paste(self):
        # Try system clipboard first
        paste_img = None
        if IMAGEGRAB_OK:
            try:
                paste_img = ImageGrab.grabclipboard()
            except Exception:
                pass
        if paste_img is None:
            paste_img = self.clipboard
        if paste_img is None:
            return
        paste_img = paste_img.convert('RGBA')
        self._stamp()
        self._float = FloatSel(paste_img, 0, 0)
        self.sel_rect = (0, 0, paste_img.width-1, paste_img.height-1)
        self.refresh()

    def copy_region(self):
        """Copy the current selection rectangle."""
        self.copy()

    def paste_at(self, x, y):
        if self.clipboard:
            self._stamp()
            self._float = FloatSel(self.clipboard.copy(), x, y)
            self.refresh()

    # ─ auto-center ───────────────────────────────────────────────────────────

    def do_auto_center(self):
        self._stamp()
        w, h = self.img.size
        self.img = auto_center(self.img, w, h)
        self.refresh()

    # ─ background removal ────────────────────────────────────────────────────

    def apply_bg_remove(self):
        """Make all accumulated bg_mask pixels transparent, then clear the mask."""
        if not self.bg_mask:
            return
        self.img = apply_bg_mask(self.img, self.bg_mask)
        self.bg_mask = set()
        self.refresh()

    def clear_bg_mask(self):
        """Discard the accumulated selection without removing anything."""
        self.bg_mask = set()
        self.refresh()

    # ─ utilities ─────────────────────────────────────────────────────────────

    def _notify_frame_change(self):
        if self.on_frame_change:
            self.on_frame_change()

    def set_zoom(self, z):
        self.zoom = z
        self.refresh()

    def resize_canvas(self, w, h):
        self._stamp()
        new_img = Image.new('RGBA', (w, h), (0,0,0,0))
        new_img.paste(self.img.resize((w,h), Image.NEAREST), (0,0))
        self.img = new_img
        self.refresh()

    def get_thumbnail(self, size=48):
        img = composite_on_checker(self.img, 4)
        img.thumbnail((size, size), Image.LANCZOS)
        return ImageTk.PhotoImage(img)

# ═════════════════════════════════════════════════════════════════════════════
#  PANELS
# ═════════════════════════════════════════════════════════════════════════════

DARK = '#0d0d1a'
MID  = '#111122'
LITE = '#1a1a3a'
ACC  = '#88aaff'
YEL  = '#ffcc44'
GRN  = '#44cc88'

def lbl(parent, text, **kw):
    kw.setdefault('bg', DARK); kw.setdefault('fg', ACC)
    kw.setdefault('font', ('Consolas', 9))
    return tk.Label(parent, text=text, **kw)

def btn(parent, text, cmd, color='#2a4a8a', **kw):
    kw.setdefault('bg', color); kw.setdefault('fg', 'white')
    kw.setdefault('font', ('Consolas', 9)); kw.setdefault('relief', tk.FLAT)
    return tk.Button(parent, text=text, command=cmd, **kw)


class FramePanel(tk.Frame):
    """Thumbnail strip showing all frames, plus add/delete/duplicate."""
    THUMB = 48

    def __init__(self, parent, canvas: RGBACanvas, **kw):
        kw.setdefault('bg', MID)
        super().__init__(parent, **kw)
        self.canvas_ref = canvas
        canvas.on_frame_change = self.refresh_current

        top = tk.Frame(self, bg=MID)
        top.pack(fill=tk.X, pady=2)
        lbl(top, 'FRAMES', bg=MID, fg=ACC).pack(side=tk.LEFT, padx=4)
        btn(top, '+', self._add,   GRN).pack(side=tk.LEFT, padx=1)
        btn(top, 'dup', self._dup, color='#2a4a2a').pack(side=tk.LEFT, padx=1)
        btn(top, '✕', self._del,   '#6a2a2a').pack(side=tk.LEFT, padx=1)

        scroll = tk.Scrollbar(self, orient=tk.HORIZONTAL)
        self.tc = tk.Canvas(self, bg='#0a0a18', height=self.THUMB+24,
                            xscrollcommand=scroll.set, highlightthickness=0)
        scroll.config(command=self.tc.xview)
        scroll.pack(side=tk.BOTTOM, fill=tk.X)
        self.tc.pack(fill=tk.BOTH, expand=True)
        self._photos = []
        self.refresh_all()

    def refresh_all(self):
        self.tc.delete('all')
        self._photos.clear()
        c = self.canvas_ref
        for i in range(len(c.frames)):
            self._draw_thumb(i)
        self._scroll_to_current()

    def refresh_current(self):
        idx = self.canvas_ref.frame_idx
        tag = f't{idx}'
        self.tc.delete(tag)
        x = 4 + idx * (self.THUMB + 10)
        old_len = len(self._photos)
        self._draw_thumb(idx)
        if len(self._photos) > old_len and idx < old_len:
            self._photos[idx] = self._photos.pop()
        self._highlight()

    def _draw_thumb(self, idx):
        c = self.canvas_ref
        # Save + restore current frame
        cur = c.frame_idx
        c.frame_idx = idx
        ph = c.get_thumbnail(self.THUMB)
        c.frame_idx = cur
        x = 4 + idx * (self.THUMB + 10)
        tag = f't{idx}'
        self.tc.create_image(x, 2, anchor='nw', image=ph, tags=tag)
        self.tc.create_text(x + self.THUMB//2, self.THUMB+8,
                            text=str(idx), fill='#aaa', font=('Consolas', 7), tags=tag)
        self.tc.tag_bind(tag, '<Button-1>', lambda e, i=idx: self._select(i))
        self._photos.append(ph)
        total_w = 4 + len(c.frames) * (self.THUMB+10)
        self.tc.config(scrollregion=(0, 0, total_w, self.THUMB+24))
        self._highlight()

    def _highlight(self):
        self.tc.delete('sel_box')
        idx = self.canvas_ref.frame_idx
        x = 4 + idx * (self.THUMB + 10)
        self.tc.create_rectangle(x-2, 0, x+self.THUMB+2, self.THUMB+16,
                                 outline=YEL, width=2, tags='sel_box')

    def _select(self, idx):
        self.canvas_ref.set_frame(idx)
        self._highlight()

    def _add(self):
        self.canvas_ref.add_frame(False)
        self.refresh_all()

    def _dup(self):
        self.canvas_ref.add_frame(True)
        self.refresh_all()

    def _del(self):
        self.canvas_ref.delete_frame()
        self.refresh_all()

    def _scroll_to_current(self):
        pass


class PalettePanel(tk.Frame):
    """256-color palette display for color picking."""

    def __init__(self, parent, canvas_ref: RGBACanvas, **kw):
        kw.setdefault('bg', MID)
        super().__init__(parent, **kw)
        self.canvas_ref  = canvas_ref
        self.palette     = list(PALETTES[PALETTE_NAMES[0]])
        self.palette_name = PALETTE_NAMES[0]
        self._swatches   = []
        self._build()

    def _build(self):
        lbl(self, 'PALETTE', bg=MID, fg=ACC, font=('Consolas', 9, 'bold')).pack(pady=(4,1))

        # Palette selector
        top = tk.Frame(self, bg=MID)
        top.pack(fill=tk.X, padx=4)
        self.pal_var = tk.StringVar(value=self.palette_name)
        cb = ttk.Combobox(top, textvariable=self.pal_var, values=PALETTE_NAMES,
                          state='readonly', width=14)
        cb.pack(side=tk.LEFT, pady=2)
        cb.bind('<<ComboboxSelected>>', self._on_pal_change)
        btn(top, '…', self._load_custom, color='#2a3a5a').pack(side=tk.LEFT, padx=2)

        # Current color indicator
        self.swatch = tk.Label(self, bg='black', width=4, height=1, relief=tk.SUNKEN)
        self.swatch.pack(pady=2)

        # Swatch grid in scrollable area
        container = tk.Frame(self, bg=MID)
        container.pack(fill=tk.BOTH, expand=True)
        vsb = tk.Scrollbar(container)
        vsb.pack(side=tk.RIGHT, fill=tk.Y)
        self.pc = tk.Canvas(container, bg=MID, highlightthickness=0,
                            yscrollcommand=vsb.set, width=168)
        vsb.config(command=self.pc.yview)
        self.pc.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self.pc.bind('<MouseWheel>', lambda e: self.pc.yview_scroll(-1*(e.delta//120), 'units'))

        self.inner = tk.Frame(self.pc, bg=MID)
        self.pc.create_window((0,0), window=self.inner, anchor='nw')
        self.inner.bind('<Configure>', lambda e: self.pc.configure(scrollregion=self.pc.bbox('all')))

        self._rebuild_swatches()

    def _rebuild_swatches(self):
        for w in self.inner.winfo_children():
            w.destroy()
        self._swatches.clear()

        def section(title, indices):
            tk.Label(self.inner, text=title, bg=MID, fg=YEL,
                     font=('Consolas', 7, 'bold'), anchor='w').pack(fill=tk.X, padx=2, pady=(4,1))
            row_f = None
            for k, idx in enumerate(indices):
                if k % 16 == 0:
                    row_f = tk.Frame(self.inner, bg=MID)
                    row_f.pack(fill=tk.X)
                r, g, b = self.palette[idx]
                sw = tk.Label(row_f, bg=f'#{r:02x}{g:02x}{b:02x}',
                              width=1, height=1, relief=tk.FLAT, cursor='hand2')
                sw.pack(side=tk.LEFT, padx=0, pady=0)
                sw.bind('<Button-1>', lambda e, i=idx: self._pick(i))
                self._swatches.append((idx, sw))

        section('SPECIAL (0=transparent)', [0])
        section('REMAP', list(range(REMAP_START, REMAP_END)))
        others = [i for i in range(1, 256) if i not in (0,) and not (REMAP_START<=i<REMAP_END)]
        section('ALL', others)

    def _pick(self, idx):
        if idx == 0:
            c = (0, 0, 0, 0)
        else:
            r, g, b = self.palette[idx]
            c = (r, g, b, 255)
        self.canvas_ref.brush_color = c
        hex_c = f'#{c[0]:02x}{c[1]:02x}{c[2]:02x}'
        self.swatch.config(bg=hex_c)
        if self.canvas_ref.on_color_pick:
            self.canvas_ref.on_color_pick(*c)

    def _on_pal_change(self, e=None):
        self.palette_name = self.pal_var.get()
        self.palette = list(PALETTES[self.palette_name])
        self._rebuild_swatches()

    def _load_custom(self):
        path = filedialog.askopenfilename(
            title='Load .pal file', filetypes=[('Palette files','*.pal'),('All','*.*')])
        if not path:
            return
        pal = load_custom_pal(path)
        if pal:
            self.palette = pal
            name = os.path.basename(path)
            PALETTES[name] = pal
            PALETTE_NAMES.append(name)
            self.pal_var.set(name)
            self._rebuild_swatches()
        else:
            messagebox.showerror('Palette', 'Could not read palette file.')

    def update_color_from_canvas(self, r, g, b, a):
        hex_c = f'#{r:02x}{g:02x}{b:02x}'
        self.swatch.config(bg=hex_c)


# ═════════════════════════════════════════════════════════════════════════════
#  SHP / VOXEL EDITOR TAB
# ═════════════════════════════════════════════════════════════════════════════

ASSET_TYPES = ['SHP', 'Voxel (2D prep)', 'UIbit']
CATEGORIES  = ['Building', 'Unit', 'Tile', 'Neutral Actor (tree/stone/ore)',
                'Projectile', 'Power', 'Superpower', 'Icon/Cameo', 'Effect']

class SHPEditorTab(tk.Frame):

    def __init__(self, parent, status_var, **kw):
        kw.setdefault('bg', DARK)
        super().__init__(parent, **kw)
        self.status_var = status_var
        self._build()

    def _build(self):
        # ── Top bar ──────────────────────────────────────────────────────
        top = tk.Frame(self, bg=MID, pady=4)
        top.pack(fill=tk.X, padx=4, pady=(4,0))

        lbl(top, 'Asset:', bg=MID).pack(side=tk.LEFT, padx=(4,2))
        self.type_var = tk.StringVar(value='SHP')
        ttk.Combobox(top, textvariable=self.type_var, values=ASSET_TYPES[:2],
                     width=14, state='readonly').pack(side=tk.LEFT)

        lbl(top, 'Category:', bg=MID).pack(side=tk.LEFT, padx=(10,2))
        self.cat_var = tk.StringVar(value=CATEGORIES[0])
        ttk.Combobox(top, textvariable=self.cat_var, values=CATEGORIES,
                     width=20, state='readonly').pack(side=tk.LEFT)

        # Frame size
        lbl(top, 'W:', bg=MID).pack(side=tk.LEFT, padx=(10,1))
        self.w_var = tk.StringVar(value='64')
        tk.Entry(top, textvariable=self.w_var, width=5, bg=LITE, fg='white',
                 insertbackground='white').pack(side=tk.LEFT)
        lbl(top, 'H:', bg=MID).pack(side=tk.LEFT, padx=(4,1))
        self.h_var = tk.StringVar(value='64')
        tk.Entry(top, textvariable=self.h_var, width=5, bg=LITE, fg='white',
                 insertbackground='white').pack(side=tk.LEFT)
        btn(top, 'Resize', self._resize, color='#2a4a6a').pack(side=tk.LEFT, padx=4)
        btn(top, 'New', self._new_canvas, GRN).pack(side=tk.LEFT, padx=2)

        # ── Toolbar ──────────────────────────────────────────────────────
        bar = tk.Frame(self, bg=MID, pady=2)
        bar.pack(fill=tk.X, padx=4)

        TOOLS = [
            ('brush',      'B',  'Brush'),
            ('eraser',     'E',  'Eraser'),
            ('fill',       'F',  'Fill'),
            ('eyedrop',    'I',  'Eyedropper'),
            ('magic_wand', 'W',  'Magic Wand (BG remove)'),
            ('select',     'S',  'Select / Move / Rotate'),
        ]
        self._tool_btns = {}
        self.canvas_area = None  # set after canvas is created
        for tool, key, tip in TOOLS:
            b = btn(bar, key, lambda t=tool: self._set_tool(t), color='#2a2a4e')
            b.pack(side=tk.LEFT, padx=1)
            b.bind('<Enter>', lambda e, t=tip: self.status_var.set(t))
            self._tool_btns[tool] = b

        lbl(bar, '  Size:', bg=MID).pack(side=tk.LEFT)
        self.bsize_var = tk.IntVar(value=1)
        tk.Spinbox(bar, from_=1, to=64, textvariable=self.bsize_var, width=4,
                   bg=LITE, fg='white', command=self._update_brush).pack(side=tk.LEFT)

        lbl(bar, '  Tol:', bg=MID).pack(side=tk.LEFT, padx=(6,1))
        self.tol_var = tk.IntVar(value=30)
        tk.Spinbox(bar, from_=0, to=255, textvariable=self.tol_var, width=4,
                   bg=LITE, fg='white', command=self._update_tol).pack(side=tk.LEFT)

        lbl(bar, '  Zoom:', bg=MID).pack(side=tk.LEFT, padx=(6,1))
        self.zoom_var = tk.StringVar(value='4')
        ttk.Combobox(bar, textvariable=self.zoom_var,
                     values=[str(z) for z in ZOOM_LEVELS], width=3,
                     state='readonly').pack(side=tk.LEFT)
        self.zoom_var.trace_add('write', lambda *a: self._update_zoom())

        # Color swatch
        self.color_box = tk.Label(bar, bg='black', width=3, height=1,
                                   relief=tk.SUNKEN)
        self.color_box.pack(side=tk.LEFT, padx=8)
        self.color_box.bind('<Button-1>', self._pick_color_dialog)

        # Action buttons
        btn(bar, 'Auto-Center', self._auto_center, color='#4a4a2a').pack(side=tk.LEFT, padx=4)
        btn(bar, 'Import Img', self._import_image, color='#2a5a3a').pack(side=tk.LEFT, padx=2)
        btn(bar, 'Apply BG', self._apply_bg, color='#7a1a7a').pack(side=tk.LEFT, padx=2)
        btn(bar, 'Clear BG', self._clear_bg, color='#3a1a4a').pack(side=tk.LEFT, padx=1)

        # Rotate controls
        lbl(bar, '  Rotate:', bg=MID).pack(side=tk.LEFT, padx=(8,1))
        self.rot_var = tk.DoubleVar(value=0)
        self.rot_spin = tk.Spinbox(bar, from_=0, to=359, textvariable=self.rot_var,
                                   width=5, bg=LITE, fg='white',
                                   command=self._apply_rotation)
        self.rot_spin.pack(side=tk.LEFT)
        btn(bar, '↺ -90', lambda: self._quick_rot(-90), color='#2a3a6a').pack(side=tk.LEFT, padx=1)
        btn(bar, '↻ +90', lambda: self._quick_rot(90),  color='#2a3a6a').pack(side=tk.LEFT, padx=1)
        btn(bar, '↔ H',   self._flip_h, color='#3a2a6a').pack(side=tk.LEFT, padx=1)
        btn(bar, '↕ V',   self._flip_v, color='#3a2a6a').pack(side=tk.LEFT, padx=1)
        btn(bar, '⊙ Stamp', self._stamp, color=GRN).pack(side=tk.LEFT, padx=2)

        # Export bar
        exp = tk.Frame(self, bg=MID, pady=2)
        exp.pack(fill=tk.X, padx=4)
        btn(exp, 'Export SHP', self._export_shp,  '#3a6a2a').pack(side=tk.LEFT, padx=2)
        btn(exp, 'Export PNG', self._export_png,  '#2a5a4a').pack(side=tk.LEFT, padx=2)
        btn(exp, 'Export Spritesheet', self._export_sheet, '#3a3a6a').pack(side=tk.LEFT, padx=2)
        btn(exp, 'Import SHP', self._import_shp,  '#5a4a2a').pack(side=tk.LEFT, padx=2)

        # ── Main area ────────────────────────────────────────────────────
        main = tk.Frame(self, bg=DARK)
        main.pack(fill=tk.BOTH, expand=True, pady=4, padx=4)

        # Canvas with scrollbars
        center = tk.Frame(main, bg=DARK)
        center.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        hsc = tk.Scrollbar(center, orient=tk.HORIZONTAL)
        vsc = tk.Scrollbar(center, orient=tk.VERTICAL)
        self.canvas = RGBACanvas(center, self.status_var)
        self.canvas.config(xscrollcommand=hsc.set, yscrollcommand=vsc.set)
        hsc.config(command=self.canvas.xview)
        vsc.config(command=self.canvas.yview)
        vsc.pack(side=tk.RIGHT, fill=tk.Y)
        hsc.pack(side=tk.BOTTOM, fill=tk.X)
        self.canvas.pack(fill=tk.BOTH, expand=True)
        self.canvas.on_color_pick = self._on_color_pick
        self.canvas.new_image(64, 64, 1)

        # Right panel
        right = tk.Frame(main, bg=MID, width=190)
        right.pack(side=tk.RIGHT, fill=tk.Y, padx=(4,0))
        right.pack_propagate(False)

        self.pal_panel = PalettePanel(right, self.canvas)
        self.pal_panel.pack(fill=tk.BOTH, expand=True)

        # Frame strip at bottom
        bot = tk.Frame(self, bg=MID)
        bot.pack(fill=tk.X, padx=4, pady=(0,4))
        self.frame_panel = FramePanel(bot, self.canvas)
        self.frame_panel.pack(fill=tk.X)

        # Lighting controls
        adj_bar = tk.Frame(self, bg=MID, pady=2)
        adj_bar.pack(fill=tk.X, padx=4)
        lbl(adj_bar, 'Brightness:', bg=MID).pack(side=tk.LEFT)
        self.bright_var = tk.DoubleVar(value=1.0)
        tk.Scale(adj_bar, from_=0.1, to=3.0, resolution=0.05, orient=tk.HORIZONTAL,
                 variable=self.bright_var, bg=MID, fg='white', length=100,
                 command=lambda v: self._apply_adjustment()).pack(side=tk.LEFT)
        lbl(adj_bar, 'Contrast:', bg=MID).pack(side=tk.LEFT, padx=(8,0))
        self.contrast_var = tk.DoubleVar(value=1.0)
        tk.Scale(adj_bar, from_=0.1, to=3.0, resolution=0.05, orient=tk.HORIZONTAL,
                 variable=self.contrast_var, bg=MID, fg='white', length=100,
                 command=lambda v: self._apply_adjustment()).pack(side=tk.LEFT)
        lbl(adj_bar, 'Saturation:', bg=MID).pack(side=tk.LEFT, padx=(8,0))
        self.sat_var = tk.DoubleVar(value=1.0)
        tk.Scale(adj_bar, from_=0.0, to=3.0, resolution=0.05, orient=tk.HORIZONTAL,
                 variable=self.sat_var, bg=MID, fg='white', length=100,
                 command=lambda v: self._apply_adjustment()).pack(side=tk.LEFT)
        btn(adj_bar, 'Apply', self._commit_adjustment, color='#2a5a2a').pack(side=tk.LEFT, padx=6)
        btn(adj_bar, 'Reset', self._reset_adjustment, color='#5a2a2a').pack(side=tk.LEFT)
        self._adj_base = None  # snapshot before adjustment

        self._highlight_tool('brush')
        self._bind_keys()

    # ─ tool helpers ──────────────────────────────────────────────────────────

    def _set_tool(self, tool):
        self.canvas.tool = tool
        self._highlight_tool(tool)
        self.status_var.set(f'Tool: {tool}')

    def _highlight_tool(self, tool):
        for t, b in self._tool_btns.items():
            b.config(bg='#4a4a8e' if t == tool else '#2a2a4e')

    def _update_brush(self):
        self.canvas.brush_size = self.bsize_var.get()

    def _update_tol(self):
        self.canvas.tolerance = self.tol_var.get()

    def _update_zoom(self):
        try:
            self.canvas.set_zoom(int(self.zoom_var.get()))
        except Exception:
            pass

    def _on_color_pick(self, r, g, b, a):
        self.color_box.config(bg=f'#{r:02x}{g:02x}{b:02x}')

    def _pick_color_dialog(self, e=None):
        from tkinter import colorchooser
        c = self.canvas.brush_color
        init = f'#{c[0]:02x}{c[1]:02x}{c[2]:02x}'
        result = colorchooser.askcolor(color=init, title='Pick brush color')
        if result and result[0]:
            r, g, b = (int(v) for v in result[0])
            self.canvas.brush_color = (r, g, b, 255)
            self.color_box.config(bg=f'#{r:02x}{g:02x}{b:02x}')

    # ─ image operations ──────────────────────────────────────────────────────

    def _new_canvas(self):
        try:
            w, h = int(self.w_var.get()), int(self.h_var.get())
        except ValueError:
            w, h = 64, 64
        self.canvas.new_image(w, h, 1)
        self.frame_panel.refresh_all()

    def _resize(self):
        try:
            w, h = int(self.w_var.get()), int(self.h_var.get())
        except ValueError:
            return
        self.canvas.resize_canvas(w, h)

    def _import_image(self):
        path = filedialog.askopenfilename(
            title='Import Image',
            filetypes=[('Images','*.png *.bmp *.jpg *.jpeg *.gif *.tga *.pcx'),
                       ('All','*.*')])
        if not path:
            return
        try:
            img = Image.open(path).convert('RGBA')
        except Exception as ex:
            messagebox.showerror('Import', str(ex))
            return
        # Match the canvas to the image's actual resolution
        w, h = img.width, img.height
        self.w_var.set(str(w))
        self.h_var.set(str(h))
        self.canvas.img = img
        self.canvas.refresh()
        self.frame_panel.refresh_all()

    def _import_shp(self):
        path = filedialog.askopenfilename(
            title='Import SHP', filetypes=[('SHP','*.shp'),('All','*.*')])
        if not path:
            return
        try:
            raw_frames, n = read_shp(path)
            # Ask palette
            pal = self.pal_panel.palette
            w_guess = int(math.sqrt(len(raw_frames[0]))) if raw_frames else 32
            h_guess = len(raw_frames[0]) // w_guess if raw_frames else 32
            w_str = simpledialog.askstring('SHP Width', 'Frame width?', initialvalue=str(w_guess))
            h_str = simpledialog.askstring('SHP Height', 'Frame height?', initialvalue=str(h_guess))
            if not w_str or not h_str:
                return
            fw, fh = int(w_str), int(h_str)
            self.canvas.frames.clear()
            for raw in raw_frames:
                indices = list(raw)
                while len(indices) < fw*fh:
                    indices.append(0)
                img = palette_indices_to_rgba(indices, pal, fw, fh)
                self.canvas.frames.append(img)
            self.canvas.frame_idx = 0
            self.w_var.set(str(fw)); self.h_var.set(str(fh))
            self.canvas.refresh()
            self.frame_panel.refresh_all()
            self.status_var.set(f'Imported {n} frames from SHP')
        except Exception as ex:
            messagebox.showerror('Import SHP', str(ex))

    def _apply_bg(self):
        """Remove all accumulated BG-mask pixels."""
        if not self.canvas.bg_mask:
            self.status_var.set('No BG selection — use Magic Wand (W) to click areas first')
            return
        n = len(self.canvas.bg_mask)
        self.canvas.apply_bg_remove()
        self.frame_panel.refresh_current()
        self.status_var.set(f'Removed {n} pixels')

    def _clear_bg(self):
        """Discard BG mask without removing anything."""
        self.canvas.clear_bg_mask()
        self.status_var.set('BG selection cleared')

    def _auto_center(self):
        self.canvas.do_auto_center()
        self.frame_panel.refresh_current()

    # ─ rotation / flip ───────────────────────────────────────────────────────

    def _apply_rotation(self):
        angle = float(self.rot_var.get())
        self.canvas.set_selection_angle(angle)

    def _quick_rot(self, delta):
        self.canvas.rotate_selection(delta)
        if self.canvas._float:
            self.rot_var.set(round(self.canvas._float.angle, 1))

    def _flip_h(self):
        self.canvas.flip_selection_h()

    def _flip_v(self):
        self.canvas.flip_selection_v()

    def _stamp(self):
        self.canvas.commit_selection()
        self.rot_var.set(0)
        self.frame_panel.refresh_current()

    # ─ adjustments ───────────────────────────────────────────────────────────

    def _apply_adjustment(self):
        if self._adj_base is None:
            self._adj_base = self.canvas.img.copy()
        br = self.bright_var.get()
        co = self.contrast_var.get()
        sa = self.sat_var.get()
        adjusted = adjust_image(self._adj_base, brightness=br, contrast=co, saturation=sa)
        self.canvas.img = adjusted
        self.canvas.refresh()

    def _commit_adjustment(self):
        self._adj_base = None
        self.frame_panel.refresh_current()

    def _reset_adjustment(self):
        if self._adj_base:
            self.canvas.img = self._adj_base.copy()
            self._adj_base = None
        self.bright_var.set(1.0)
        self.contrast_var.set(1.0)
        self.sat_var.set(1.0)
        self.canvas.refresh()

    # ─ export ───────────────────────────────────────────────────────────────

    def _export_shp(self):
        path = filedialog.asksaveasfilename(
            title='Export SHP', defaultextension='.shp',
            filetypes=[('SHP','*.shp'),('All','*.*')])
        if not path:
            return
        pal = self.pal_panel.palette
        frames_idx = [rgba_to_palette_indices(f, pal) for f in self.canvas.frames]
        w, h = self.canvas.img.size
        write_shp(path, frames_idx, w, h)
        self.status_var.set(f'Exported {len(self.canvas.frames)} frames → {os.path.basename(path)}')

    def _export_png(self):
        path = filedialog.asksaveasfilename(
            title='Export PNG', defaultextension='.png',
            filetypes=[('PNG','*.png'),('All','*.*')])
        if not path:
            return
        if len(self.canvas.frames) == 1:
            self.canvas.img.save(path)
        else:
            base, ext = os.path.splitext(path)
            for i, f in enumerate(self.canvas.frames):
                f.save(f'{base}_{i:04d}{ext}')
        self.status_var.set(f'Exported PNG')

    def _export_sheet(self):
        """Export all frames as a horizontal spritesheet PNG."""
        path = filedialog.asksaveasfilename(
            title='Export Spritesheet', defaultextension='.png',
            filetypes=[('PNG','*.png'),('All','*.*')])
        if not path:
            return
        frames = self.canvas.frames
        fw, fh = frames[0].size
        sheet = Image.new('RGBA', (fw * len(frames), fh), (0,0,0,0))
        for i, f in enumerate(frames):
            sheet.paste(f, (i * fw, 0))
        sheet.save(path)
        self.status_var.set(f'Spritesheet {fw*len(frames)}×{fh} → {os.path.basename(path)}')

    # ─ keyboard ─────────────────────────────────────────────────────────────

    def _bind_keys(self):
        self.bind_all('<Control-c>', lambda e: self._copy())
        self.bind_all('<Control-v>', lambda e: self._paste())
        self.bind_all('<Control-z>', lambda e: None)  # placeholder
        self.bind_all('<Return>',    lambda e: self._stamp())
        self.bind_all('<Escape>',    lambda e: self.canvas.cancel_selection())
        self.bind_all('<b>',         lambda e: self._set_tool('brush'))
        self.bind_all('<e>',         lambda e: self._set_tool('eraser'))
        self.bind_all('<f>',         lambda e: self._set_tool('fill'))
        self.bind_all('<i>',         lambda e: self._set_tool('eyedrop'))
        self.bind_all('<w>',         lambda e: self._set_tool('magic_wand'))
        self.bind_all('<s>',         lambda e: self._set_tool('select'))

    def _copy(self):
        self.canvas.copy()

    def _paste(self):
        self.canvas.paste()
        self.frame_panel.refresh_current()


# ═════════════════════════════════════════════════════════════════════════════
#  UIBIT CREATOR TAB
# ═════════════════════════════════════════════════════════════════════════════

class UIbitTab(tk.Frame):

    def __init__(self, parent, status_var, **kw):
        kw.setdefault('bg', DARK)
        super().__init__(parent, **kw)
        self.status_var  = status_var
        self._src_image  = None
        self._result     = None
        self._photo      = None
        self._build()

    def _build(self):
        top = tk.Frame(self, bg=MID, pady=4)
        top.pack(fill=tk.X, padx=4, pady=(4,0))

        lbl(top, 'UIbit Type:', bg=MID).pack(side=tk.LEFT, padx=(4,2))
        self.type_var = tk.StringVar(value=list(UIBIT_TYPES.keys())[0])
        cb = ttk.Combobox(top, textvariable=self.type_var,
                          values=list(UIBIT_TYPES.keys()), width=30, state='readonly')
        cb.pack(side=tk.LEFT)
        cb.bind('<<ComboboxSelected>>', self._on_type_change)

        btn(top, 'Import Source Image', self._import_src, color='#2a5a3a').pack(side=tk.LEFT, padx=8)
        btn(top, 'Clear Source', self._clear_src, color='#5a2a2a').pack(side=tk.LEFT, padx=2)
        btn(top, 'Generate UIbit', self._generate, color=GRN).pack(side=tk.LEFT, padx=8)
        btn(top, 'Export PNG', self._export, color='#2a4a6a').pack(side=tk.LEFT, padx=2)

        main = tk.Frame(self, bg=DARK)
        main.pack(fill=tk.BOTH, expand=True, padx=4, pady=4)

        # Left: info panel
        left = tk.Frame(main, bg=MID, width=300)
        left.pack(side=tk.LEFT, fill=tk.Y, padx=(0,4))
        left.pack_propagate(False)

        lbl(left, 'UIbit Information', bg=MID, fg=YEL, font=('Consolas',9,'bold')).pack(pady=(6,2))
        self.info_text = tk.Text(left, bg=LITE, fg='#ccddff', font=('Consolas',9),
                                 wrap=tk.WORD, height=12, relief=tk.FLAT)
        self.info_text.pack(fill=tk.BOTH, expand=True, padx=4, pady=4)

        lbl(left, 'Source Preview', bg=MID, fg=ACC).pack(pady=(4,2))
        self.src_label = tk.Label(left, bg='#1a1a1a', width=150, height=8,
                                  text='No source image', fg='#666', font=('Consolas',8))
        self.src_label.pack(pady=4, padx=4)

        # Right: result preview
        right = tk.Frame(main, bg=DARK)
        right.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        lbl(right, 'UIbit Preview', bg=DARK, fg=YEL, font=('Consolas',9,'bold')).pack(pady=(0,2))
        previewframe = tk.Frame(right, bg='#1a1a1a', relief=tk.SUNKEN, bd=1)
        previewframe.pack(fill=tk.BOTH, expand=True)
        hsc = tk.Scrollbar(previewframe, orient=tk.HORIZONTAL)
        vsc = tk.Scrollbar(previewframe)
        self.preview = tk.Canvas(previewframe, bg='#1a1a1a', highlightthickness=0,
                                 xscrollcommand=hsc.set, yscrollcommand=vsc.set)
        vsc.config(command=self.preview.yview)
        hsc.config(command=self.preview.xview)
        vsc.pack(side=tk.RIGHT, fill=tk.Y)
        hsc.pack(side=tk.BOTTOM, fill=tk.X)
        self.preview.pack(fill=tk.BOTH, expand=True)

        self._on_type_change()

    def _on_type_change(self, e=None):
        t = self.type_var.get()
        if t not in UIBIT_TYPES:
            return
        w, h, frames, desc, inst = UIBIT_TYPES[t]
        self.info_text.delete('1.0', tk.END)
        self.info_text.insert(tk.END,
            f'Type: {t}\n'
            f'Size: {w}×{h} px\n'
            f'Frames: {frames}\n\n'
            f'Description:\n{desc}\n\n'
            f'Instructions:\n{inst}\n')
        self.status_var.set(f'UIbit: {t}  ({w}×{h})')

    def _import_src(self):
        path = filedialog.askopenfilename(
            title='Import Source', filetypes=[('Images','*.png *.jpg *.bmp *.gif'),('All','*.*')])
        if not path:
            return
        try:
            self._src_image = Image.open(path).convert('RGBA')
            thumb = self._src_image.copy()
            thumb.thumbnail((150, 80), Image.LANCZOS)
            ph = ImageTk.PhotoImage(composite_on_checker(thumb, 4))
            self._src_photo = ph
            self.src_label.config(image=ph, text='')
        except Exception as ex:
            messagebox.showerror('Import', str(ex))

    def _clear_src(self):
        self._src_image = None
        self.src_label.config(image='', text='No source image')

    def _generate(self):
        t = self.type_var.get()
        result = generate_uibit_canvas(t, self._src_image)
        self._result = result
        self._show_preview(result)
        self.status_var.set(f'Generated {t}: {result.width}×{result.height}')

    def _show_preview(self, img):
        chk = composite_on_checker(img, 8)
        # Scale to fit reasonably
        disp = chk.copy()
        disp.thumbnail((800, 600), Image.NEAREST)
        ph = ImageTk.PhotoImage(disp)
        self._photo = ph
        self.preview.delete('all')
        self.preview.create_image(0, 0, anchor='nw', image=ph)
        self.preview.config(scrollregion=(0, 0, disp.width, disp.height))

    def _export(self):
        if self._result is None:
            messagebox.showinfo('Export', 'Generate a UIbit first.')
            return
        path = filedialog.asksaveasfilename(
            title='Export UIbit PNG', defaultextension='.png',
            filetypes=[('PNG','*.png'),('All','*.*')])
        if path:
            self._result.save(path)
            self.status_var.set(f'Exported UIbit → {os.path.basename(path)}')


# ═════════════════════════════════════════════════════════════════════════════
#  IMAGE EDITOR / MIXER TAB
# ═════════════════════════════════════════════════════════════════════════════

BLEND_MODES = ['normal','multiply','screen','add','difference','overlay']

class ImageEditorTab(tk.Frame):

    def __init__(self, parent, status_var, **kw):
        kw.setdefault('bg', DARK)
        super().__init__(parent, **kw)
        self.status_var = status_var
        self._img_a  = None
        self._img_b  = None
        self._result = None
        self._photo  = None
        self._build()

    def _build(self):
        top = tk.Frame(self, bg=MID, pady=4)
        top.pack(fill=tk.X, padx=4, pady=(4,0))

        btn(top, 'Open Image A', self._open_a, GRN).pack(side=tk.LEFT, padx=4)
        btn(top, 'Open Image B', self._open_b, color='#2a5a6a').pack(side=tk.LEFT, padx=2)
        lbl(top, '  Blend:', bg=MID).pack(side=tk.LEFT)
        self.blend_var = tk.StringVar(value='normal')
        ttk.Combobox(top, textvariable=self.blend_var, values=BLEND_MODES,
                     width=12, state='readonly').pack(side=tk.LEFT)
        lbl(top, '  α:', bg=MID).pack(side=tk.LEFT)
        self.alpha_var = tk.DoubleVar(value=0.5)
        tk.Scale(top, from_=0.0, to=1.0, resolution=0.01, orient=tk.HORIZONTAL,
                 variable=self.alpha_var, bg=MID, fg='white', length=120).pack(side=tk.LEFT)
        btn(top, 'Mix!', self._mix, color='#6a3a8a').pack(side=tk.LEFT, padx=6)
        btn(top, 'Send to SHP Editor', self._send_to_shp, color='#3a4a6a').pack(side=tk.LEFT, padx=4)
        btn(top, 'Export', self._export, color='#3a6a2a').pack(side=tk.LEFT, padx=2)

        # Adjustment bar (for single image)
        adj = tk.Frame(self, bg=MID, pady=2)
        adj.pack(fill=tk.X, padx=4)
        lbl(adj, 'Edit A —  Brightness:', bg=MID).pack(side=tk.LEFT)
        self.bright_var = tk.DoubleVar(value=1.0)
        tk.Scale(adj, from_=0.1, to=3.0, resolution=0.05, orient=tk.HORIZONTAL,
                 variable=self.bright_var, bg=MID, fg='white', length=80,
                 command=lambda v: self._preview_adj()).pack(side=tk.LEFT)
        lbl(adj, 'Contrast:', bg=MID).pack(side=tk.LEFT)
        self.contrast_var = tk.DoubleVar(value=1.0)
        tk.Scale(adj, from_=0.1, to=3.0, resolution=0.05, orient=tk.HORIZONTAL,
                 variable=self.contrast_var, bg=MID, fg='white', length=80,
                 command=lambda v: self._preview_adj()).pack(side=tk.LEFT)
        lbl(adj, 'Saturation:', bg=MID).pack(side=tk.LEFT)
        self.sat_var = tk.DoubleVar(value=1.0)
        tk.Scale(adj, from_=0.0, to=3.0, resolution=0.05, orient=tk.HORIZONTAL,
                 variable=self.sat_var, bg=MID, fg='white', length=80,
                 command=lambda v: self._preview_adj()).pack(side=tk.LEFT)
        btn(adj, 'Apply', self._apply_adj, color='#2a5a2a').pack(side=tk.LEFT, padx=6)
        btn(adj, 'BG Remove A', self._bg_remove_a, color='#5a2a5a').pack(side=tk.LEFT, padx=2)

        # ── Canvases for A, B, Result ─────────────────────────────────
        main = tk.Frame(self, bg=DARK)
        main.pack(fill=tk.BOTH, expand=True, padx=4, pady=4)

        def img_panel(parent, title):
            f = tk.Frame(parent, bg=MID)
            f.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=2)
            lbl(f, title, bg=MID, fg=YEL, font=('Consolas',9,'bold')).pack(pady=2)
            c = tk.Canvas(f, bg='#0a0a18', highlightthickness=0)
            c.pack(fill=tk.BOTH, expand=True)
            return c

        self.cv_a      = img_panel(main, 'Image A')
        self.cv_b      = img_panel(main, 'Image B')
        self.cv_result = img_panel(main, 'Result')

        self._ph_a = self._ph_b = self._ph_r = None

        # Allow clicking on A canvas for BG removal
        self.cv_a.bind('<Button-1>', self._click_a_canvas)
        self._bg_mode = False

    def _show_on(self, cv, img, ph_attr):
        if img is None:
            cv.delete('all'); return
        disp = composite_on_checker(img, 8)
        disp.thumbnail((400, 400), Image.LANCZOS)
        ph = ImageTk.PhotoImage(disp)
        setattr(self, ph_attr, ph)
        cv.delete('all')
        cv.create_image(0, 0, anchor='nw', image=ph)
        cv.config(scrollregion=(0,0,disp.width,disp.height))

    def _open_a(self):
        path = filedialog.askopenfilename(filetypes=[('Images','*.png *.jpg *.bmp *.gif *.tga'),('All','*.*')])
        if path:
            self._img_a = Image.open(path).convert('RGBA')
            self._show_on(self.cv_a, self._img_a, '_ph_a')
            self.status_var.set(f'Image A: {self._img_a.width}×{self._img_a.height}')

    def _open_b(self):
        path = filedialog.askopenfilename(filetypes=[('Images','*.png *.jpg *.bmp *.gif *.tga'),('All','*.*')])
        if path:
            self._img_b = Image.open(path).convert('RGBA')
            self._show_on(self.cv_b, self._img_b, '_ph_b')
            self.status_var.set(f'Image B: {self._img_b.width}×{self._img_b.height}')

    def _mix(self):
        if self._img_a is None:
            messagebox.showinfo('Mix', 'Open Image A first.'); return
        if self._img_b is None:
            # Just show A
            self._result = self._img_a.copy()
        else:
            mode  = self.blend_var.get()
            alpha = self.alpha_var.get()
            try:
                self._result = blend_images(self._img_a, self._img_b, mode, alpha)
            except Exception as ex:
                messagebox.showerror('Mix error', str(ex)); return
        self._show_on(self.cv_result, self._result, '_ph_r')
        self.status_var.set(f'Mixed: {self._result.width}×{self._result.height}')

    def _preview_adj(self):
        if self._img_a is None:
            return
        adj = adjust_image(self._img_a, self.bright_var.get(),
                           self.contrast_var.get(), self.sat_var.get())
        self._show_on(self.cv_a, adj, '_ph_a')

    def _apply_adj(self):
        if self._img_a is None:
            return
        self._img_a = adjust_image(self._img_a, self.bright_var.get(),
                                    self.contrast_var.get(), self.sat_var.get())
        self.bright_var.set(1.0); self.contrast_var.set(1.0); self.sat_var.set(1.0)
        self._show_on(self.cv_a, self._img_a, '_ph_a')

    def _bg_remove_a(self):
        if self._img_a is None:
            return
        self._bg_mode = True
        self.status_var.set('Click on background color in Image A to remove it')

    def _click_a_canvas(self, e):
        if not self._bg_mode or self._img_a is None:
            return
        img = self._img_a
        # Map canvas coords to image coords
        disp_w = self.cv_a.winfo_width()
        disp_h = self.cv_a.winfo_height()
        # Find display scale
        temp = img.copy()
        temp.thumbnail((400, 400), Image.LANCZOS)
        sx = img.width  / temp.width
        sy = img.height / temp.height
        ix = int(e.x * sx)
        iy = int(e.y * sy)
        ix = max(0, min(ix, img.width-1))
        iy = max(0, min(iy, img.height-1))
        # Tolerance from... use 30
        self._img_a = remove_background(self._img_a, ix, iy, 30)
        self._show_on(self.cv_a, self._img_a, '_ph_a')
        self._bg_mode = False
        self.status_var.set('Background removed from Image A')

    def _send_to_shp(self):
        src = self._result or self._img_a
        if src is None:
            messagebox.showinfo('Send', 'No result image to send.'); return
        # Signal to main window (handled via event)
        self.event_generate('<<SendToSHP>>', data=None)
        self._pending_send = src

    def _export(self):
        src = self._result or self._img_a
        if src is None:
            messagebox.showinfo('Export', 'Nothing to export.'); return
        path = filedialog.asksaveasfilename(
            defaultextension='.png', filetypes=[('PNG','*.png'),('All','*.*')])
        if path:
            src.save(path)
            self.status_var.set(f'Exported → {os.path.basename(path)}')


# ═════════════════════════════════════════════════════════════════════════════
#  MAIN WINDOW
# ═════════════════════════════════════════════════════════════════════════════

class AssetCreator(tk.Tk):

    def __init__(self):
        super().__init__()
        self.title('CnC Asset Creator for OpenRA')
        self.geometry('1380x900')
        self.configure(bg=DARK)
        self.minsize(900, 600)

        style = ttk.Style(self)
        try:
            style.theme_use('clam')
        except Exception:
            pass
        style.configure('TCombobox', fieldbackground=LITE, background=MID,
                        foreground='white', selectbackground='#3a3a5e',
                        selectforeground='white')
        style.configure('TNotebook',       background=DARK, borderwidth=0)
        style.configure('TNotebook.Tab',   background=MID,  foreground=ACC,
                        padding=[10, 4], font=('Consolas', 9, 'bold'))
        style.map('TNotebook.Tab',
                  background=[('selected', '#2a2a5a')],
                  foreground=[('selected', 'white')])

        self._build_menu()
        self._build_status()
        self._build_tabs()

    def _build_menu(self):
        mb = tk.Menu(self, bg=MID, fg='white',
                     activebackground='#3a3a6a', activeforeground='white')
        self.config(menu=mb)

        fm = tk.Menu(mb, tearoff=0, bg=MID, fg='white',
                     activebackground='#3a3a6a')
        fm.add_command(label='New SHP Canvas…',  command=self._menu_new,      accelerator='Ctrl+N')
        fm.add_command(label='Import Image…',    command=self._menu_import,   accelerator='Ctrl+I')
        fm.add_command(label='Import SHP…',      command=self._menu_open_shp)
        fm.add_separator()
        fm.add_command(label='Export SHP…',      command=self._menu_save_shp, accelerator='Ctrl+S')
        fm.add_command(label='Export PNG…',      command=self._menu_save_png)
        fm.add_separator()
        fm.add_command(label='Exit',             command=self.quit)
        mb.add_cascade(label='File', menu=fm)

        em = tk.Menu(mb, tearoff=0, bg=MID, fg='white',
                     activebackground='#3a3a6a')
        em.add_command(label='Copy',             command=self._menu_copy,     accelerator='Ctrl+C')
        em.add_command(label='Paste',            command=self._menu_paste,    accelerator='Ctrl+V')
        em.add_separator()
        em.add_command(label='Auto-Center',      command=self._menu_center)
        em.add_command(label='Remove Background (click)',
                       command=lambda: self.shp_tab._set_tool('magic_wand'))
        em.add_separator()
        em.add_command(label='Stamp / Commit Selection', command=self._menu_stamp, accelerator='Enter')
        em.add_command(label='Cancel Selection',          command=self._menu_cancel, accelerator='Esc')
        mb.add_cascade(label='Edit', menu=em)

        tm = tk.Menu(mb, tearoff=0, bg=MID, fg='white',
                     activebackground='#3a3a6a')
        for tool, key, tip in [
            ('brush',      'B', 'Brush'),
            ('eraser',     'E', 'Eraser'),
            ('fill',       'F', 'Fill'),
            ('eyedrop',    'I', 'Eyedropper'),
            ('magic_wand', 'W', 'Magic Wand'),
            ('select',     'S', 'Select / Rotate'),
        ]:
            tm.add_command(label=f'{tip}  ({key})',
                           command=lambda t=tool: self.shp_tab._set_tool(t))
        mb.add_cascade(label='Tools', menu=tm)

        hm = tk.Menu(mb, tearoff=0, bg=MID, fg='white',
                     activebackground='#3a3a6a')
        hm.add_command(label='About', command=self._about)
        hm.add_command(label='Keyboard Shortcuts', command=self._shortcuts)
        mb.add_cascade(label='Help', menu=hm)

    def _build_status(self):
        self.status_var = tk.StringVar(value='Welcome to CnC Asset Creator')
        sb = tk.Label(self, textvariable=self.status_var,
                      bg='#080812', fg=ACC, font=('Consolas', 9),
                      anchor='w', padx=8)
        sb.pack(side=tk.BOTTOM, fill=tk.X)

    def _build_tabs(self):
        self.nb = ttk.Notebook(self)
        self.nb.pack(fill=tk.BOTH, expand=True, padx=2, pady=2)

        self.shp_tab  = SHPEditorTab(self.nb,  self.status_var)
        self.uibit_tab = UIbitTab(self.nb,      self.status_var)
        self.img_tab  = ImageEditorTab(self.nb, self.status_var)

        self.nb.add(self.shp_tab,   text='  SHP / Voxel Editor  ')
        self.nb.add(self.uibit_tab, text='  UIbit Creator  ')
        self.nb.add(self.img_tab,   text='  Image Editor / Mixer  ')

        # Wire "Send to SHP" from mixer
        self.img_tab.bind('<<SendToSHP>>', self._receive_from_mixer)

    # ─ menu commands ─────────────────────────────────────────────────────────

    def _menu_new(self):
        self.nb.select(0)
        self.shp_tab._new_canvas()

    def _menu_import(self):
        self.nb.select(0)
        self.shp_tab._import_image()

    def _menu_open_shp(self):
        self.nb.select(0)
        self.shp_tab._import_shp()

    def _menu_save_shp(self):
        self.nb.select(0)
        self.shp_tab._export_shp()

    def _menu_save_png(self):
        self.nb.select(0)
        self.shp_tab._export_png()

    def _menu_copy(self):
        self.shp_tab.canvas.copy()

    def _menu_paste(self):
        self.shp_tab.canvas.paste()
        self.shp_tab.frame_panel.refresh_current()

    def _menu_center(self):
        self.nb.select(0)
        self.shp_tab._auto_center()

    def _menu_stamp(self):
        self.shp_tab._stamp()

    def _menu_cancel(self):
        self.shp_tab.canvas.cancel_selection()

    def _receive_from_mixer(self, event):
        src = getattr(self.img_tab, '_pending_send', None)
        if src:
            self.nb.select(0)
            self.shp_tab.canvas.img = src.copy()
            self.shp_tab.canvas.refresh()
            self.shp_tab.frame_panel.refresh_current()
            self.status_var.set('Image received from mixer into SHP editor')

    def _about(self):
        messagebox.showinfo('About',
            'CnC Asset Creator for OpenRA\n\n'
            'Create SHPs, Voxel-prep images, and UIbits.\n\n'
            'Palette files loaded from:\n'
            f'{_pal_dir() or "(not found — using generated fallback palettes)"}\n\n'
            'Tools: Brush (B), Eraser (E), Fill (F),\n'
            'Eyedropper (I), Magic Wand (W), Select (S)\n\n'
            'Select tool: drag to select, click inside to lift,\n'
            'drag rotation handle (top circle) for 360° rotation,\n'
            'or type angle in the Rotate spin box.\n'
            'Enter to stamp, Esc to cancel.')

    def _shortcuts(self):
        messagebox.showinfo('Keyboard Shortcuts',
            'B  — Brush\n'
            'E  — Eraser\n'
            'F  — Fill\n'
            'I  — Eyedropper\n'
            'W  — Magic Wand (background removal)\n'
            'S  — Select / Move / Rotate\n\n'
            'Ctrl+C  — Copy selection (or full frame)\n'
            'Ctrl+V  — Paste (from internal or system clipboard)\n'
            'Enter   — Stamp / commit floating selection\n'
            'Esc     — Cancel / deselect\n\n'
            'Rotate spin box: type any angle 0–359°\n'
            'Rotation handle: drag the teal circle above selection\n'
            '↺ −90 / ↻ +90 buttons for quick steps\n\n'
            'Right-click on canvas: eyedrop color at cursor\n'
            'Auto-Center button: centers content in frame')


# ═════════════════════════════════════════════════════════════════════════════
#  ENTRY POINT
# ═════════════════════════════════════════════════════════════════════════════

def main():
    app = AssetCreator()
    app.mainloop()

if __name__ == '__main__':
    main()
