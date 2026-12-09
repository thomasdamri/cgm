"""Map each DXF colour to its IsoDraw pen (width and real colour), using the CGM of the same drawing.

IsoDraw's DXF export turns every pen into a colour number and drops the pen's width and colour.
The CGM still has both. This script lines the two files up and, for each DXF colour, finds which
CGM pen drew the same line segments.

    python cgm_pen_map.py drawing.cgm                         # list the pens in the CGM
    python cgm_pen_map.py drawing.cgm drawing.dxf > map.json  # colour map for render_svg.py

The first form needs only the standard library; the second also needs ezdxf.
"""
import json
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


def colour_hex(b, table):
    if len(b) >= 3:
        return "#" + b.hex()  # direct colour
    return "#" + (table.get(int.from_bytes(b, "big"), b"").hex() or "??????")


class CGM:
    def __init__(self, data):
        self.vdc_type, self.vdc_bits, self.vdc_real = 0, 16, ("fixed", 16, 16)
        self.modes = {"line": 1, "edge": 1}
        self.table = {}
        self.segments = []  # (mid_x, mid_y, (width, colour))
        line = {"width": None, "colour": b"\x01"}
        edge = {"width": None, "colour": b"\x01", "visible": False}

        for cls, eid, p in walk(data):
            k = (cls, eid)
            if k == (1, 3):
                self.vdc_type = struct.unpack(">h", p[:2])[0]
            elif k == (3, 1):
                self.vdc_bits = struct.unpack(">h", p[:2])[0]
            elif k == (3, 2):
                form, a, b = struct.unpack(">hhh", p[:6])
                self.vdc_real = ("float" if form == 0 else "fixed", a, b)
            elif k == (2, 3):
                self.modes["line"] = struct.unpack(">h", p[:2])[0]
            elif k == (2, 5):
                self.modes["edge"] = struct.unpack(">h", p[:2])[0]
            elif k == (5, 34):  # colour table, 8-bit defaults
                for i in range(1, len(p) - 2, 3):
                    self.table[p[0] + i // 3] = p[i : i + 3]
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
            elif k in ((4, 1), (4, 2)):  # polyline, disjoint polyline
                pts = self.points(p)
                pairs = zip(pts, pts[1:]) if eid == 1 else zip(pts[::2], pts[1::2])
                self.add(pairs, (line["width"], colour_hex(line["colour"], self.table)))
            elif k in ((4, 7), (4, 11)) and edge["visible"]:  # polygon, rectangle edges
                pts = self.points(p)
                if eid == 11:
                    (x0, y0), (x1, y1) = pts[:2]
                    pts = [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
                pen = (edge["width"], colour_hex(edge["colour"], self.table))
                self.add(zip(pts, pts[1:] + pts[:1]), pen)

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
            best = (matched, votes)
    return best[0], best[1], (sx + sy) / 2, sx / sy


def main():
    data = open(sys.argv[1], "rb").read()
    if data[:5].upper() == b"BEGMF":
        sys.exit("This is a clear-text CGM; it only handles binary CGM.")
    cgm = CGM(data)

    if len(sys.argv) == 2:  # just list the pens
        print("width mode:", MODES.get(cgm.modes["line"]))
        for (width, col), n in Counter(s[2] for s in cgm.segments).most_common():
            print(f"{n:8} segments   width {width if width is not None else 'default'}   {col}")
        return

    dxf_segs, dxf_counts = dxf_segments(sys.argv[2])
    matched, votes, scale, aspect = match(cgm, dxf_segs)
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
