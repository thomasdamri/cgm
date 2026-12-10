"""Map each DXF colour to its IsoDraw pen (width and real colour), using the CGM of the same drawing.

IsoDraw's DXF export turns every pen into a colour number and drops the pen's width and colour.
The CGM still has both. This script lines the two files up and, for each DXF colour, finds which
CGM pen drew the same line segments.

    python cgm_pen_map.py drawing.cgm                         # list the pens in the CGM
    python cgm_pen_map.py drawing.cgm drawing.dxf > map.json  # colour map for render_svg.py
    python cgm_pen_map.py drawing.cgm drawing.dxf --fills fills.json > map.json

--fills also writes the CGM's solid fills (which IsoDraw's DXF export drops) as polygons in DXF
coordinates, so they can be added back as HATCH entities before rendering.

The first form needs only the standard library; the second also needs ezdxf.
"""
import argparse
import json
import math
import struct
import sys
from collections import Counter, defaultdict

MODES = {0: "absolute", 1: "scaled", 2: "fractional", 3: "mm"}


# ---------------------------------------------------------------- CGM side


def walk(data):
    """Yield (class, id, params) for each element in a binary CGM."""
    i = 0
    while i + 2 <= len(data):
        head = int.from_bytes(data[i : i + 2], "big")
        i += 2
        cls, eid, n = head >> 12, (head >> 5) & 0x7F, head & 0x1F
        if n < 31:  # short form
            params = data[i : i + n]
            i += n + (n & 1)
        else:  # long form, possibly split into partitions
            params, more = b"", True
            while more:
                word = int.from_bytes(data[i : i + 2], "big")
                i += 2
                more, n = word & 0x8000, word & 0x7FFF
                params += data[i : i + n]
                i += n + (n & 1)
        yield cls, eid, params
        if (cls, eid) == (1, 12):  # defaults replacement holds nested elements
            yield from walk(params)


def guess_number(b):
    """Decode a non-VDC real (scaled widths) from its byte length."""
    if len(b) == 8:
        return struct.unpack(">d", b)[0]
    f = struct.unpack(">f", b)[0]
    if 1e-6 < abs(f) < 1e6:
        return f
    whole, frac = struct.unpack(">hH", b)  # 16.16 fixed point
    return whole + frac / 65536


def ellipse(c, d1, d2, n=48):
    """Polygon through an ellipse given its centre and two conjugate diameter end points."""
    ax, ay, bx, by = d1[0] - c[0], d1[1] - c[1], d2[0] - c[0], d2[1] - c[1]
    return [
        (c[0] + ax * math.cos(t) + bx * math.sin(t), c[1] + ay * math.cos(t) + by * math.sin(t))
        for t in (2 * math.pi * k / n for k in range(n))
    ]


class CGM:
    def __init__(self, data):
        self.vdc_type, self.vdc_bits, self.vdc_real = 0, 16, ("fixed", 16, 16)
        self.modes = {"line": 1, "edge": 1}
        self.int_bits = 16
        self.colour_mode = 0  # 0 indexed (via the colour table), 1 direct RGB
        self.colour_bits = 8  # bits per R/G/B component
        self.colour_index_bits = 8
        self.colour_extent = None  # (min RGB, max RGB) the components are scaled between
        self.table = {}  # colour index -> "#rrggbb"
        self.segments = []  # (mid_x, mid_y, (width, colour))
        self.index_bits = 16
        self.fills = []  # (colour, [ring, ...]) for each solid-filled shape
        self.skipped = Counter()  # filled shapes in styles we don't recreate
        line = {"width": None, "colour": b"\x01"}
        edge = {"width": None, "colour": b"\x01", "visible": False}
        fill = {"style": 0, "colour": b"\x01"}
        figure = None  # rings collected between BEGIN FIGURE and END FIGURE

        def add_fill(rings):
            rings = [r for r in rings if len(r) >= 3]
            col = self.colour_hex(fill["colour"])
            if not rings or fill["style"] in (0, 4):  # hollow / empty
                return
            if fill["style"] != 1:
                self.skipped["pattern/hatch fill"] += 1
            elif set(col[1:]) == {"f"}:
                self.skipped["white fill (mask)"] += 1  # see note in main()
            else:
                self.fills.append((col, rings))

        def closed_shape(ring):
            if figure is not None:  # closed primitives inside a figure are separate regions
                figure.extend([ring, []])
            else:
                add_fill([ring])

        def integer(p):  # an "I" parameter, at the current integer precision
            return int.from_bytes(p[: self.int_bits // 8], "big", signed=True)

        for cls, eid, p in walk(data):
            k = (cls, eid)
            if k == (1, 3):
                self.vdc_type = struct.unpack(">h", p[:2])[0]
            elif k == (1, 4):
                self.int_bits = integer(p)
            elif k == (1, 6):
                self.index_bits = integer(p)
            elif k == (1, 7):
                self.colour_bits = integer(p)
            elif k == (1, 8):
                self.colour_index_bits = integer(p)
            elif k == (1, 10):  # colour value extent: min RGB then max RGB
                v = self.components(p, 6)
                self.colour_extent = (v[:3], v[3:])
            elif k == (2, 2):
                self.colour_mode = struct.unpack(">h", p[:2])[0]
            elif k == (3, 1):
                self.vdc_bits = integer(p)
            elif k == (3, 2):
                form, a, b = struct.unpack(">hhh", p[:6])
                self.vdc_real = ("float" if form == 0 else "fixed", a, b)
            elif k == (2, 3):
                self.modes["line"] = struct.unpack(">h", p[:2])[0]
            elif k == (2, 5):
                self.modes["edge"] = struct.unpack(">h", p[:2])[0]
            elif k == (5, 34):  # colour table: start index, then RGB entries
                ni, nc = self.colour_index_bits // 8, 3 * self.colour_bits // 8
                start = int.from_bytes(p[:ni], "big")
                for j, off in enumerate(range(ni, len(p) - nc + 1, nc)):
                    self.table[start + j] = self.rgb(p[off : off + nc])
            elif k == (5, 3):
                line["width"] = self.width(p, self.modes["line"])
            elif k == (5, 4):
                line["colour"] = p
            elif k == (5, 28):
                edge["width"] = self.width(p, self.modes["edge"])
            elif k == (5, 29):
                edge["colour"] = p
            elif k == (5, 30):
                edge["visible"] = struct.unpack(">h", p[:2])[0] == 1
            elif k == (5, 22):
                fill["style"] = struct.unpack(">h", p[:2])[0]  # 1 = solid
            elif k == (5, 23):
                fill["colour"] = p
            elif k == (0, 8):  # BEGIN FIGURE
                figure = [[]]
            elif k == (3, 10) and figure is not None:  # NEW REGION
                figure.append([])
            elif k == (0, 9) and figure is not None:  # END FIGURE
                add_fill(figure)
                figure = None
            elif figure is not None and k in ((4, 1), (4, 26)):  # boundary pieces of a figure
                pts = self.points(p) if eid == 1 else self.bezier(p)
                ring = figure[-1]
                ring.extend(pts[1:] if ring and ring[-1] == pts[0] else pts)
            elif k == (4, 26):
                pass  # stroked Bézier: its DXF polyline vertices won't line up, so not matched
            elif k in ((4, 1), (4, 2)):  # polyline, disjoint polyline
                pts = self.points(p)
                pairs = zip(pts, pts[1:]) if eid == 1 else zip(pts[::2], pts[1::2])
                self.add(pairs, (line["width"], self.colour_hex(line["colour"])))
            elif k in ((4, 7), (4, 11)):  # polygon, rectangle
                pts = self.points(p)
                if eid == 11:
                    (x0, y0), (x1, y1) = pts[:2]
                    pts = [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
                closed_shape(pts)
                if edge["visible"]:
                    pen = (edge["width"], self.colour_hex(edge["colour"]))
                    self.add(zip(pts, pts[1:] + pts[:1]), pen)
            elif k == (4, 8):  # polygon set: points with edge flags; flags 2/3 close a ring
                rings, ring = [], []
                size = 2 * self.vdc_size() + 2
                for i in range(0, len(p) - size + 1, size):
                    ring.append(self.points(p[i : i + size - 2])[0])
                    if int.from_bytes(p[i + size - 2 : i + size], "big", signed=True) in (2, 3):
                        rings.append(ring)
                        ring = []
                rings.append(ring)
                if figure is not None:
                    figure.extend(rings + [[]])
                else:
                    add_fill(rings)
            elif k == (4, 12):  # circle: centre, radius
                (cx, cy), r = self.points(p)[0], self.vdc_values(p)[2]
                closed_shape(ellipse((cx, cy), (cx + r, cy), (cx, cy + r)))
            elif k == (4, 17):  # ellipse: centre and two conjugate diameter end points
                closed_shape(ellipse(*self.points(p)[:3]))

    def components(self, p, count):
        n = self.colour_bits // 8
        return [int.from_bytes(p[i * n : (i + 1) * n], "big") for i in range(count)]

    def rgb(self, p):
        """Three colour components, scaled by the colour value extent, as #rrggbb."""
        top = (1 << self.colour_bits) - 1
        lo, hi = self.colour_extent or ((0, 0, 0), (top, top, top))
        return "#" + "".join(
            f"{min(255, max(0, round(255 * (v - l) / (h - l)))) if h != l else 0:02x}"
            for v, l, h in zip(self.components(p, 3), lo, hi)
        )

    def colour_hex(self, p):
        if self.colour_mode == 1:
            return self.rgb(p)
        index = int.from_bytes(p[: self.colour_index_bits // 8], "big")
        return self.table.get(index, f"#?? (index {index} not in colour table)")

    def vdc_values(self, p):
        if self.vdc_type == 0:
            n = self.vdc_bits // 8
            return [int.from_bytes(p[i : i + n], "big", signed=True) for i in range(0, len(p) - n + 1, n)]
        form, a, b = self.vdc_real
        if form == "float":
            fmt = "f" if a + b <= 32 else "d"
            return list(struct.unpack(f">{len(p) // struct.calcsize(fmt)}{fmt}", p))
        n = (a + b) // 8
        return [
            int.from_bytes(p[i : i + a // 8], "big", signed=True)
            + int.from_bytes(p[i + a // 8 : i + n], "big") / (1 << b)
            for i in range(0, len(p) - n + 1, n)
        ]

    def points(self, p):
        v = self.vdc_values(p)
        return list(zip(v[::2], v[1::2]))

    def vdc_size(self):
        return self.vdc_bits // 8 if self.vdc_type == 0 else sum(self.vdc_real[1:]) // 8

    def bezier(self, p):
        """Sample a POLYBEZIER (continuity 1: groups of 4 points; 2: 4 then 3 each)."""
        n = self.index_bits // 8
        continuous = int.from_bytes(p[:n], "big", signed=True) == 2
        pts = self.points(p[n:])
        if continuous:  # each curve after the first starts where the previous one ended
            curves = [pts[0:4]] + [pts[i - 1 : i + 3] for i in range(4, len(pts) - 2, 3)]
        else:
            curves = [pts[i : i + 4] for i in range(0, len(pts) - 3, 4)]
        out = []
        for p0, p1, p2, p3 in curves:
            for s in range(1 if out and out[-1] == p0 else 0, 13):
                t = s / 12
                u = 1 - t
                out.append(tuple(
                    u**3 * a + 3 * u * u * t * b + 3 * u * t * t * c + t**3 * d
                    for a, b, c, d in zip(p0, p1, p2, p3)
                ))
        return out

    def width(self, p, mode):
        return self.vdc_values(p)[0] if mode == 0 else guess_number(p)

    def add(self, pairs, pen):
        if set(pen[1][1:]) == {"f"}:  # skip white strokes: IsoDraw halos sit on top of real lines
            return
        for (x0, y0), (x1, y1) in pairs:
            self.segments.append(((x0 + x1) / 2, (y0 + y1) / 2, pen))


# ---------------------------------------------------------------- DXF side


def dxf_segments(path):
    import ezdxf

    doc = ezdxf.readfile(path)
    layer_aci = {layer.dxf.name: abs(layer.dxf.color) for layer in doc.layers}
    segments, counts = [], Counter()

    def visit(entities):
        for e in entities:
            kind = e.dxftype()
            if kind == "INSERT":
                visit(e.virtual_entities())
                continue
            aci = e.dxf.get("color", 256)
            if aci == 256:
                aci = layer_aci.get(e.dxf.layer, 7)
            counts[aci] += 1
            if kind == "LINE":
                pts, closed = [e.dxf.start, e.dxf.end], False
            elif kind == "LWPOLYLINE":
                pts, closed = list(e.get_points("xy")), e.closed
            elif kind == "POLYLINE" and (e.is_2d_polyline or e.is_3d_polyline):
                pts, closed = list(e.points()), e.is_closed
            else:
                continue
            if closed:
                pts.append(pts[0])
            for a, b in zip(pts, pts[1:]):
                segments.append(((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, aci))

    visit(doc.modelspace())
    return segments, counts


# ---------------------------------------------------------------- matching


def bbox(segs):
    xs, ys = [s[0] for s in segs], [s[1] for s in segs]
    return min(xs), min(ys), max(xs), max(ys)


def match(cgm, dxf_segs):
    cx0, cy0, cx1, cy1 = bbox(cgm.segments)
    dx0, dy0, dx1, dy1 = bbox(dxf_segs)
    sx, sy = (dx1 - dx0) / (cx1 - cx0), (dy1 - dy0) / (cy1 - cy0)  # DXF units per VDC unit
    tol = 2e-4 * max(cx1 - cx0, cy1 - cy0)

    grid = defaultdict(list)
    for x, y, pen in cgm.segments:
        grid[round(x / tol), round(y / tol)].append((x, y, pen))

    best = None
    for flip in (False, True):  # in case one file has Y pointing down
        votes = defaultdict(Counter)
        for x, y, aci in dxf_segs:
            cx = cx0 + (x - dx0) / sx
            cy = cy1 - (y - dy0) / sy if flip else cy0 + (y - dy0) / sy
            gx, gy = round(cx / tol), round(cy / tol)
            near = [c for i in (-1, 0, 1) for j in (-1, 0, 1) for c in grid.get((gx + i, gy + j), [])]
            hit = min(near, key=lambda c: (c[0] - cx) ** 2 + (c[1] - cy) ** 2, default=None)
            if hit and (hit[0] - cx) ** 2 + (hit[1] - cy) ** 2 <= tol**2:
                votes[aci][hit[2]] += 1
        matched = sum(sum(v.values()) for v in votes.values())
        if best is None or matched > best[0]:
            best = (matched, votes, flip)
    matched, votes, flip = best

    def to_dxf(x, y):  # CGM coordinates -> DXF coordinates
        return dx0 + (x - cx0) * sx, dy0 + ((cy1 - y) if flip else (y - cy0)) * sy

    return matched, votes, (sx + sy) / 2, sx / sy, to_dxf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cgm")
    ap.add_argument("dxf", nargs="?")
    ap.add_argument("--fills", help="also write the CGM's solid fills, in DXF coordinates, here")
    args = ap.parse_args()

    data = open(args.cgm, "rb").read()
    if data[:5].upper() == b"BEGMF":
        sys.exit("This is a clear-text CGM; it only handles binary CGM.")
    cgm = CGM(data)

    if not args.dxf:  # just list the pens and fills
        print("width mode:", MODES.get(cgm.modes["line"]))
        print(f"colours: {'direct RGB' if cgm.colour_mode == 1 else 'indexed'}, "
              f"{cgm.colour_bits}-bit components, {cgm.colour_index_bits}-bit indices, "
              f"extent {cgm.colour_extent or 'default'}, {len(cgm.table)} table entries")
        for (width, col), n in Counter(s[2] for s in cgm.segments).most_common():
            print(f"{n:8} segments   width {width if width is not None else 'default'}   {col}")
        print(f"\n{len(cgm.fills)} solid fills:", dict(Counter(c for c, _ in cgm.fills)))
        if cgm.skipped:
            print("not recreated:", dict(cgm.skipped))
        return

    dxf_segs, dxf_counts = dxf_segments(args.dxf)
    matched, votes, scale, aspect, to_dxf = match(cgm, dxf_segs)

    if args.fills:
        # White fills are skipped: IsoDraw uses them to mask lines, and drawn behind the lines
        # they'd hide nothing on a white background and show as white patches in a dark theme.
        fills = [
            {"colour": col, "rings": [[[round(v, 4) for v in to_dxf(x, y)] for x, y in r] for r in rings]}
            for col, rings in cgm.fills
        ]
        with open(args.fills, "w") as f:
            json.dump(fills, f)
        print(f"{len(fills)} fills written to {args.fills}; not recreated: {dict(cgm.skipped)}",
              file=sys.stderr)
    absolute = cgm.modes["line"] == 0

    pens = {}
    for aci in sorted(dxf_counts):
        if aci not in votes:
            continue
        (width, col), n = votes[aci].most_common(1)[0]
        pens[str(aci)] = {
            # Absolute CGM widths are in drawing units, so scale them into DXF units.
            "width": round(width * scale, 4) if absolute and width is not None else width,
            "colour": col,
            "agreement": round(n / sum(votes[aci].values()), 3),
            "segments": sum(votes[aci].values()),
        }

    for aci, pen in pens.items():
        if pen["agreement"] < 0.95:
            print(f"WARNING: DXF colour {aci} only {pen['agreement']:.0%} agreement", file=sys.stderr)

    print(json.dumps({
        "width_units": "dxf" if absolute else MODES.get(cgm.modes["line"]),
        "matched": f"{matched}/{len(dxf_segs)} DXF segments",
        "scale_dxf_per_vdc": round(scale, 6),
        "aspect_check": round(aspect, 4),  # should be ~1.0
        "pens": pens,
        "unmatched_colours": sorted(set(dxf_counts) - set(votes)),
    }, indent=2))


if __name__ == "__main__":
    main()
