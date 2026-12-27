"""Three vector figures derived from the observation design and rational checks."""
from __future__ import annotations

from fractions import Fraction as Q
import json
from math import sqrt
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

INK = "#143243"
TEAL = "#00655F"
OCHRE = "#A64228"
GREY = "#435B6C"
EDGE = "#CDD9DB"
PALE = "#D0EBE7"
WIDTH = 454


def text(c: Canvas, x: float, y: float, s: str, size: float = 9, color: str = INK,
         font: str = "Helvetica", align: str = "left") -> None:
    c.setFont(font, size)
    c.setFillColor(HexColor(color))
    {"left": c.drawString, "center": c.drawCentredString, "right": c.drawRightString}[align](x, y, s)


def line(c: Canvas, x: float, y: float, u: float, v: float,
         color: str = EDGE, width: float = 0.6) -> None:
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(color))
    c.line(x, y, u, v)


BOLD = "Helvetica-Bold"
WHITE = "#FFFFFF"


def dot(c: Canvas, x: float, y: float, radius: float, color: str, hollow: bool = False) -> None:
    c.setLineWidth(1.4)
    c.setStrokeColor(HexColor(color))
    c.setFillColor(HexColor(WHITE if hollow else color))
    c.circle(x, y, radius, stroke=1, fill=1)


def choices() -> None:
    result = json.loads(Path("checks/results.json").read_bytes())
    law = result["four"][0]
    if law["early"] != "1/2" or law["rates"] != ["1/3", "5/11", "1/2", "3/5"]:
        raise ValueError("Unexpected observation")
    a, b = map(Q, result["projection"]["brackets"][-2:])
    if not 3*a*a < 2 < 3*b*b:
        raise ValueError("The upper endpoint is not bracketed")
    c = Canvas("choices.pdf", pagesize=(WIDTH, 143), invariant=1)
    c.setTitle("One distribution, four questions")
    rates = [float(Q(x)) for x in law["rates"]]

    def at(v: float) -> float:
        return 142 + 300*v

    text(c, 0, 131, "WHAT IS KNOWN", 8, GREY, BOLD)
    text(c, at(0), 131, "POSSIBLE REFERENCE SWITCH PROBABILITIES", 8, GREY, BOLD)
    for tick in range(6):
        x = at(tick/5)
        line(c, x, 14, x, 119)
        text(c, x, 2, f"{tick/5:g}", 8.8, GREY, align="center")
    for i, (label, subset) in enumerate([
        ("Independent timing", rates[:1]),
        ("One rule for both sites", rates[::3]),
        ("One rule at each site", rates),
        ("Neither rule required", []),
    ]):
        y = 107-26*i
        text(c, 0, y-3, label, 9.5, INK, BOLD)
        line(c, at(0), y, at(1 if subset else sqrt(2/3)), y)
        if subset:
            for v in subset:
                dot(c, at(v), y, 3.3, TEAL)
        else:
            high = sqrt(2/3)
            line(c, at(0), y, at(high), y, OCHRE, 2.3)
            for v in (0., high):
                dot(c, at(v), y, 3.5, OCHRE, True)
            text(c, at(high)+8, y-3, "0.8165", 9, OCHRE, BOLD)
    for idx, shift in enumerate((-5, -6, 5, 6)):
        text(c, at(rates[idx])+shift, 63, law["rates"][idx], 8.5, TEAL, BOLD, "center")
    c.save()


def panels() -> None:
    c = Canvas("panels.pdf", pagesize=(WIDTH, 133), invariant=1)
    c.setTitle("The three observed tables and their overlapping variables")
    headers = ("Reference", "Final 2", "Final 3", "Pair at 2", "Pair at 3")
    signs = [
        ("Finals", "R", "F2", "F3", "", "", "8"),
        ("Site 2", "R", "F2", "", "Y21  Y22", "", "16"),
        ("Site 3", "R", "", "F3", "", "Y31  Y32", "16"),
    ]
    for idx, word in enumerate(("Panel", *headers, "Cells")):
        text(c, (0, 92, 153, 214, 284, 362, 437)[idx], 120, word, 8.9, GREY, BOLD,
             "center" if idx else "left")
    line(c, 0, 111, 454, 111, INK, .85)
    for idx, row in enumerate(signs):
        y = 92 - 36*idx
        text(c, 0, y-3, row[0], 10, INK, BOLD)
        for j, (x, word) in enumerate(zip((92, 153, 214, 284, 362), row[1:-1])):
            if not word:
                line(c, x-5, y, x+5, y, EDGE, 1.15)
                continue
            w = 51 if j < 3 else 68
            c.setFillColor(HexColor(PALE if j < 3 else "#F9E9DF"))
            c.roundRect(x-w/2, y-11, w, 22, 4, fill=1, stroke=0)
            text(c, x, y-3.5, word, 10, TEAL if j < 3 else OCHRE, BOLD, "center")
        text(c, 437, y-3.5, row[-1], 11, INK, BOLD, "center")
        line(c, 0, y-18, WIDTH, y-18)
    c.save()


def gap() -> None:
    c = Canvas("gap.pdf", pagesize=(WIDTH, 177), invariant=1)
    c.setTitle("The role of the residual final covariance")
    text(c, 0, 165, "GAP IN REFERENCE RATES", 8, GREY, BOLD)

    def x(t: float) -> float:
        return 34 + 280*t/.15

    def y(t: float) -> float:
        return 35 + 112*t/.2

    for j in range(5):
        u = j/20
        line(c, x(0), y(u), x(.15), y(u))
        text(c, 24, y(u)-3, f"{u:g}", 9, GREY, align="right")
    for j in range(4):
        u = j/20
        text(c, x(u), 19, f"{u:g}", 9, GREY, align="center")
    text(c, x(.075), 2, "Maximum relative timing departure", 9.6, INK, BOLD, "center")
    line(c, x(0), y(1/6), x(.15), y(1/6), OCHRE, 2)
    for step in range(150):
        a, b = step/1000, (step+1)/1000
        line(c, x(a), y(8*a/(3*(3-2*a))), x(b), y(8*b/(3*(3-2*b))), TEAL, 2)
    result = json.loads(Path("checks/stability.json").read_bytes())
    for row in result["comparisons"]:
        for k, color in (("fixed", TEAL), ("shrinking", OCHRE)):
            d, g = (Q(row[k][name]) for name in ("timing", "gap"))
            expected = 8*d/(3*(3-2*d)) if k == "fixed" else Q(1, 6)
            if g != expected:
                raise ValueError("Unexpected reference difference")
            if d >= Q(1, 500) and d <= Q(3, 20):
                dot(c, x(float(d)), y(float(g)), 2.9, color)
    for g, color in ((0., TEAL), (1/6, OCHRE)):
        dot(c, x(0), y(g), 3.3, color, True)
    text(c, 324, 137, "Shrinking residual C", 10, OCHRE, BOLD)
    text(c, 324, 124, "Gap stays at 1/6", 9, GREY)
    text(c, 324, 98, "Fixed residual C", 10, TEAL, BOLD)
    text(c, 324, 85, "Gap tends to zero", 9, GREY)
    c.save()


if __name__ == "__main__":
    choices()
    panels()
    gap()
