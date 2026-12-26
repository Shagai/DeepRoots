"""Two vector figures. Numerical markers use the rational brackets in family.py."""

from __future__ import annotations

from fractions import Fraction
from math import log10
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

sys.path.insert(0, str(Path(__file__).resolve().parent))
from family import SCALES, bracket

INK = "#142F40"
TEAL = "#006961"
OCHRE = "#A13E24"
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


def mechanism() -> None:
    c = Canvas("mechanism.pdf", pagesize=(WIDTH, 138), invariant=1)
    c.setTitle("One switch, two sign choices and one report")
    bold = "Helvetica-Bold"

    def arrow(x: float, y: float, color: str = GREY) -> None:
        c.setFillColor(HexColor(color))
        a = c.beginPath()
        a.moveTo(x-5, y+3)
        a.lineTo(x, y)
        a.lineTo(x-5, y-3)
        a.close()
        c.drawPath(a, fill=1, stroke=0)

    def symbol(x: float, y: float, s: str, sub: str = "i") -> None:
        text(c, x-5, y, s, 13, TEAL, "Times-Italic")
        text(c, x+4, y-2, sub, 9, TEAL, "Times-Italic")

    for x, title in [(0, "1   Switch"), (184, "2   Copy"), (325, "3   Select and report")]:
        text(c, x, 123, title, 10, INK, bold)
    for x, w in [(0, 149), (184, 105), (325, 128)]:
        line(c, x, 117, x+w, 117, INK, .9)

    for y, label, first, second, sub in [(67, "Active", "H", "D", "*"),
                                          (40, "Inactive", "L", "L", "i")]:
        c.setFillColor(HexColor("#F0F6F6"))
        c.rect(0, y-3, 149, 24, fill=1, stroke=0)
        text(c, 7, y+5, label, 9, GREY, bold)
        symbol(78, y+4, first, "" if first == "H" else sub)
        symbol(127, y+4, second, sub)
    text(c, 77, 98, "Early", 8.5, GREY, align="center")
    text(c, 126, 98, "Pre-copy", 8.5, GREY, align="center")
    text(c, 0, 19, "Select a row with one switch.", 8.5, GREY)
    line(c, 149, 61, 180, 61, GREY, .9)
    arrow(181, 61)

    c.setFillColor(HexColor(PALE))
    c.rect(184, 37, 105, 51, fill=1, stroke=0)
    text(c, 236.5, 70, "Observed final", 9, TEAL, bold, "center")
    symbol(236.5, 48, "F")
    text(c, 236.5, 98, "Copy the realized R", 8.5, GREY, align="center")
    text(c, 236.5, 19, "or keep the pre-copy sign.", 8.5, GREY, align="center")
    line(c, 289, 61, 321, 61, TEAL, .9)
    arrow(322, 61, TEAL)
    c.setFillColor(HexColor(PALE))
    c.rect(325, 37, 128, 51, fill=1, stroke=0)
    text(c, 389, 70, "Observed reading", 9, TEAL, bold, "center")
    symbol(389, 48, "Y")
    text(c, 389, 98, "Choose early or final.", 8.5, GREY, align="center")
    text(c, 389, 19, "Apply the reading error.", 8.5, GREY, align="center")
    line(c, 0, 7, WIDTH, 7)
    c.showPage()
    c.save()


def scales() -> None:
    c = Canvas("scales.pdf", pagesize=(WIDTH, 218), invariant=1)
    c.setTitle("Error departure and rate difference over eighteen orders of magnitude")
    x0, x1, y0, y1 = 38.0, 438.0, 29.0, 186.0

    def x(log_p: float) -> float:
        return x0 + (x1-x0)*(log_p+20)/18

    def y(log_gap: float) -> float:
        return y0 + (y1-y0)*(log_gap+21)/21

    def power(u: float, v: float, n: int) -> None:
        text(c, u, v, "10", 9, GREY, align="right")
        text(c, u+.5, v+3.6, str(n), 7, GREY)

    for n in (0, -4, -8, -12, -16, -20):
        line(c, x0, y(n), x1, y(n))
        if n:
            power(x0-19, y(n)-3, n)
        else:
            text(c, x0-9, y(n)-3, "1", 9, GREY, align="right")
    for n in (-20, -16, -12, -8, -4, -2):
        line(c, x(n), y0, x(n), y1, EDGE, .42)
        power(x(n)-.3, y0-13, n)
    line(c, x0, y0, x1, y0, GREY)
    line(c, x0, y0, x0, y1, GREY)
    text(c, (x0+x1)/2, 1, "Scale p", 9, INK, "Helvetica-Oblique", "center")

    path = c.beginPath()
    for i, (n, f) in enumerate([(-20, .25), (-20, 13), (-2, 13), (-2, .25)]):
        (path.lineTo if i else path.moveTo)(x(n), y(n+log10(f)))
    path.close()
    c.setFillColor(HexColor("#ADE0D9"))
    c.drawPath(path, stroke=0, fill=1)
    line(c, x0, y(log10(4/21)), x1, y(log10(4/21)), OCHRE, 1.6)
    for exponent in SCALES:
        t = bracket(Fraction(1, 10**exponent))
        d = (t.d_low+t.d_high)/2
        c.setFillColor(HexColor(TEAL))
        c.setStrokeColor(HexColor("#FFFFFF"))
        c.setLineWidth(1)
        c.circle(x(-exponent), y(log10(d)), 3.7, fill=1, stroke=1)

    c.setFillColor(HexColor(TEAL))
    c.circle(x0+2, 205.4, 3, fill=1, stroke=0)
    text(c, x0+10, 202, "Error departure", 9, TEAL, "Helvetica-Bold")
    c.setFillColor(HexColor("#ADE0D9"))
    c.rect(152, 201, 15, 8, fill=1, stroke=0)
    text(c, 172, 202, "Proved range", 9, INK)
    line(c, 276, 205, 292, 205, OCHRE, 1.6)
    text(c, 298, 202, "Reference gap   4/21", 9, OCHRE, "Helvetica-Bold")
    c.showPage()
    c.save()


if __name__ == "__main__":
    mechanism()
    scales()
