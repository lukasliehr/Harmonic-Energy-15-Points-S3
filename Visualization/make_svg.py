#!/usr/bin/env python3
"""Writes two-triangles-and-torus.svg: the minimizer for 15 points on the three-sphere.

    python3 Visualization/make_svg.py

The picture is an animated SVG without scripts. The configuration `C*` of the theorem consists of the points a_j = (-w^j, 0) and
b_k = (0, -w^k) on two orthogonal great circles and of the nine points c_jk = (w^j, w^k)/√2 on the torus |z| = |w|, where w = e^{2πi/3}. The
picture shows this torus as a torus of revolution: the phase of the first coordinate is the angle about the vertical axis and the phase of
the second one is the angle around the tube. The first great circle is then the middle circle of the tube, and the second one is the axis.
So the angles are true, the distances are not; on the axis the picture only shows the order of the three points. The lines on the torus join
the 18 pairs c_jk, c_jk' and c_jk, c_j'k. The rotation by 120 degrees about the axis leaves the picture invariant, so the animation stores a
turn of 120 degrees and repeats it. The program uses the standard library of Python only.
"""
import math
import os

# ---- the configuration ----------------------------------------------------------------------------
W3 = [(1.0, 0.0), (-0.5, math.sqrt(0.75)), (-0.5, -math.sqrt(0.75))]
H = math.sqrt(0.5)
X = ([(-u, -v, 0.0, 0.0) for u, v in W3] + [(0.0, 0.0, -u, -v) for u, v in W3]
     + [(H * u, H * v, H * r, H * s) for u, v in W3 for r, s in W3])
N = len(X)
ENERGY = sum(1 / math.dist(X[i], X[j]) ** 2 for i in range(N) for j in range(i))
assert N == 15 and abs(ENERGY - (883 / 14 - 27 * math.sqrt(2) / 7)) < 1e-12

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY = 226, 204                        # the place of the centre of the torus in the picture
UNIT = 80.0                              # the length of a unit in the picture
RING, TUBE = 1.55, 0.7                   # the radii of the torus
ELEV = math.radians(40)                  # the elevation of the camera
STEPS = 20                               # stored positions per 120 degrees: every 6 degrees
PIECES = 8                               # a line is drawn as a polygon with this number of sides
SHIFT = math.radians(40)                 # the angle around the tube of the phase 0
BALL = 7.6                               # the radius of a point in the picture
DUR = 16                                 # the time of a turn of 120 degrees, in seconds
PAGE, INK, INK2, MUTED, HAZE = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69", "#e3e5e9"
BLUE, GREEN, RED = "#2a78d6", "#149a6b", "#d2622a"      # the points on the torus, on the first circle, on the second circle
TURNS = [math.radians(7) + j * 2 * math.pi / 3 / STEPS for j in range(STEPS + 1)]


def place(a, b, turn):
    """The place in the picture of the point of the torus with the phases a, b after a rotation, and the cosine of the angle between the
    normal of the torus and the direction to the camera (positive: the front of the torus)."""
    b += SHIFT
    r, height = RING + TUBE * math.cos(b), TUBE * math.sin(b)
    right, depth = r * math.cos(a + turn), r * math.sin(a + turn)
    front = math.cos(b) * math.sin(a + turn) * math.cos(ELEV) + math.sin(b) * math.sin(ELEV)
    return CX + UNIT * right, CY - UNIT * (height * math.cos(ELEV) - depth * math.sin(ELEV)), front


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def mix(color, other, t):
    a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (color, other))
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def animation(tag, attr, values, extra=""):
    return f'<{tag} attributeName="{attr}"{extra} dur="{DUR}s" repeatCount="indefinite" values="{";".join(values)}"/>'


def curve(point_of, color, wide):
    """A curve that is given by PIECES+1 points (right, up, front) for every rotation; its colour fades on the far side."""
    ds, colors, widths = [], [], []
    for turn in TURNS:
        q = [point_of(k / PIECES, turn) for k in range(PIECES + 1)]
        ds.append("M" + "L".join(f"{num(x)} {num(y)}" for x, y, _ in q))
        d = q[PIECES // 2][2]
        colors.append(mix(color, HAZE, min(0.88, max(0.08, 0.5 - 0.75 * d))))
        widths.append(num(wide * (2.1 + 0.8 * d), 2))
    return (f'<path d="{ds[0]}" stroke="{colors[0]}" stroke-width="{widths[0]}">' + animation("animate", "d", ds)
            + animation("animate", "stroke", colors) + animation("animate", "stroke-width", widths) + "</path>")


PH = 2 * math.pi / 3


def torus_lines():
    r = [curve(lambda s, t, j=j, k=k: place((j + s) * PH, k * PH, t), INK2, 1.0) for j in range(3) for k in range(3)]
    return r + [curve(lambda s, t, j=j, k=k: place(j * PH, (k + s) * PH, t), INK2, 1.0) for j in range(3) for k in range(3)]


def core(a, turn):
    """The place of the point with the phase a on the middle circle of the tube, and its depth in units of the radius."""
    right, depth = RING * math.cos(a + turn), RING * math.sin(a + turn)
    return CX + UNIT * right, CY + UNIT * depth * math.sin(ELEV), math.sin(a + turn)


def core_lines():
    return [curve(lambda s, t, j=j: core((j + s + 0.5) * PH, t), GREEN, 0.9) for j in range(3)]


def ball(q, g, size=1.0, soft=0.5, gain=1.1):
    """A moving point: a pale copy, and over it a copy in full colour that fades on the far side."""
    pos = [f"{num(x)} {num(y)}" for x, y, _ in q]
    rad = [num(size * BALL * (1 + 0.1 * d), 2) for _, _, d in q]
    near = [num(min(1.0, max(0.0, soft + gain * d)), 2) for _, _, d in q]
    r = animation("animate", "r", rad)
    return (f'<g transform="translate({pos[0]})">' + animation("animateTransform", "transform", pos, ' type="translate"')
            + f'<circle r="{rad[0]}" fill="url(#{g}f)">{r}</circle><circle r="{rad[0]}" fill="url(#{g})" opacity="{near[0]}">{r}'
            + animation("animate", "opacity", near) + "</circle></g>")


AXIS = (1.5, 0.0, -1.5)                  # the heights of the three points on the axis


def axis():
    """The axis with the three points b_k; they do not move."""
    x, ys = CX, [CY - UNIT * h * math.cos(ELEV) for h in AXIS]
    top, end = CY - UNIT * 2.05 * math.cos(ELEV), CY + UNIT * 2.05 * math.cos(ELEV)
    return (f'<line x1="{x}" y1="{num(top)}" x2="{x}" y2="{num(end)}" stroke="{RED}" stroke-width="1.9" stroke-opacity=".55" stroke-linecap="round"/>'
            + "".join(f'<circle cx="{x}" cy="{num(y)}" r="{num(BALL, 2)}" fill="url(#r{"" if h >= 0 else "f"})"/>' for y, h in zip(ys, AXIS)))


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops) + "</radialGradient>")


TX = 462                                 # the left edge of the text


def shape(y, corners, turn, g, color, first, second):
    """A row of the legend: a regular polygon in the plane of its great circle, and two lines of text."""
    cx, r = TX + 28, 25
    at = [(cx + r * math.cos(turn + 2 * math.pi * k / corners), y - r * math.sin(turn + 2 * math.pi * k / corners)) for k in range(corners)]
    polygon = " ".join(f"{num(px)},{num(py)}" for px, py in at)
    return (f'<circle cx="{cx}" cy="{y}" r="{r}" fill="none" stroke="{color}" stroke-width="1.6" stroke-opacity=".45"/>'
            f'<polygon points="{polygon}" fill="{color}" fill-opacity=".07" stroke="{color}" stroke-width="1.2" stroke-opacity=".7" stroke-linejoin="round"/>'
            + "".join(f'<circle cx="{num(px)}" cy="{num(py)}" r="4.6" fill="url(#{g})"/>' for px, py in at)
            + f'<text x="{TX + 70}" y="{y - 3}" font-size="14" fill="{INK2}">{first}</text>'
            f'<text x="{TX + 70}" y="{y + 15}" font-size="12.5" fill="{MUTED}">{second}</text>')


def check_loop():
    """After 120 degrees the points a_j and c_jk stand where a_{j+1} and c_{j+1,k} stood at the beginning."""
    for j in range(3):
        assert all(abs(x - y) < 1e-9 for x, y in zip(core(math.pi + j * PH, TURNS[-1]), core(math.pi + (j + 1) * PH, TURNS[0])))
        for k in range(3):
            assert all(abs(x - y) < 1e-9 for x, y in zip(place(j * PH, k * PH, TURNS[-1]), place((j + 1) * PH, k * PH, TURNS[0])))


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The minimizer for 15 points on the three-sphere: two orthogonal triangles and nine points on a torus</title>',
        '<desc id="d">Fifteen points on the unit sphere of four-dimensional space: a regular triangle on each of two orthogonal great circles, and a grid '
        'of three by three points on the torus between them. The torus is drawn as a torus of revolution; the first circle is the middle circle of the '
        f'tube, the second circle is the axis. The harmonic energy 883/14 - 27√2/7 = {ENERGY:.4f}… of this configuration is the minimum for 15 points.</desc>',
        "<defs>", gradient("b", BLUE), gradient("g", GREEN), gradient("r", RED), gradient("bf", BLUE, 0.55), gradient("gf", GREEN, 0.55), gradient("rf", RED, 0.45),
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".17"/><stop offset=".6" stop-color="#141a2a" stop-opacity=".05"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>', "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="396" rx="150" ry="11" fill="url(#shadow)"/>',
        # the torus: in a projection without perspective its picture is the ellipse of the middle circle of the tube, thickened by the radius of the tube
        *(f'<ellipse cx="{CX}" cy="{CY}" rx="{num(UNIT * RING)}" ry="{num(UNIT * RING * math.sin(ELEV))}" fill="none" stroke="{c}" stroke-width="{num(2 * UNIT * TUBE * q)}"/>'
          for q, c in ((1.0, "#e4e7ec"), (0.86, "#e9ebef"), (0.7, "#eef0f3"), (0.5, "#f3f4f6"), (0.28, "#f7f8f9"))),
        axis(),
        '<g fill="none" stroke-linecap="round" stroke-linejoin="round">', *core_lines(), *torus_lines(), "</g>",
        *(ball([core(math.pi + j * PH, t) for t in TURNS], "g", 0.95, 0.6, 0.35) for j in range(3)),
        *(ball([place(j * PH, k * PH, t) for t in TURNS], "b") for j in range(3) for k in range(3)),
        f'<text x="{TX}" y="50" font-size="13" fill="{MUTED}">Harmonic energy of 15 points on S³</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35"><tspan x="{TX}" y="80">Two orthogonal triangles</tspan>'
        f'<tspan x="{TX}" y="108">and nine points on a torus</tspan></text>',
        shape(154, 3, math.pi, "g", GREEN, "Three points: a regular triangle", "on a great circle"),
        shape(214, 3, math.pi, "r", RED, "Three points: a regular triangle", "on the orthogonal great circle"),
        f'<circle cx="{TX + 28}" cy="263" r="6" fill="url(#b)"/><text x="{TX + 70}" y="268" font-size="14" fill="{INK2}">Nine points: a grid on the torus</text>',
        f'<text font-size="12.5" fill="{MUTED}"><tspan x="{TX}" y="298">Left: the torus drawn as a torus of revolution. One circle is</tspan>'
        f'<tspan x="{TX}" y="315">the middle circle of the tube, the other one is the axis.</tspan></text>',
        f'<line x1="{TX}" y1="336" x2="{W - 44}" y2="336" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="363" font-size="12" fill="{MUTED}">Minimal harmonic energy</text>',
        f'<text x="{TX}" y="396" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">883/14 − 27√2/7</text>', "</svg>"]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "two-triangles-and-torus.svg")
    check_loop()
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
