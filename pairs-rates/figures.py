"""Two diagrams for the working paper. reportlab 4.4.9. All dimensions in points."""
from __future__ import annotations

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

INK = "#152E40"
TEAL = "#006F68"
RUST = "#A14429"
MUTED = "#435B6C"
EDGE = "#B4C8CD"
PALE = "#E6F3F0"
W = 464


def text(c: Canvas, x: float, y: float, s: str, color: str = INK,
         size: float = 10, bold: bool = False, at: str = "left") -> None:
    c.setFillColor(HexColor(color))
    c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
    {"left": c.drawString, "right": c.drawRightString, "center": c.drawCentredString}[at](x, y, s)


def diagram() -> None:
    c = Canvas("draw.pdf", pagesize=(W, 148), invariant=1)
    c.setTitle("One nonreference site")
    def frame(x: int, y: int, w: int, h: int, name: str, line: str, out: bool = False) -> None:
        c.setFillColor(HexColor(PALE if out else "#F2F5F6"))
        c.rect(x, y, w, h, fill=1, stroke=0)
        text(c, x+w/2, y+h-15, name, TEAL if out else INK, 10, True, "center")
        text(c, x+w/2, y+h-29, line, MUTED, 9, False, "center")

    def arrow(x: float, y: float, u: float, v: float) -> None:
        c.setLineWidth(1)
        c.setStrokeColor(HexColor(MUTED))
        c.line(x, y, u, v)
        a, b = ((x-u)/abs(u-x), 0) if u != x else (0, (y-v)/abs(v-y))
        for d in (-1, 1):
            c.line(u, v, u+4*a+d*2*b, v+4*b+d*2*a)

    frame(0, 58, 93, 40, "Site switch", "one draw")
    frame(125, 104, 122, 40, "Early sign", "own block or baseline")
    frame(125, 11, 122, 40, "Before copying", "reference or baseline")
    frame(277, 11, 82, 40, "Final", "keep or copy", True)
    frame(380, 57, 84, 43, "Reading", "select, then flip", True)
    c.setStrokeColor(HexColor(MUTED))
    c.line(93, 78, 109, 78)
    c.line(109, 31, 109, 124)
    arrow(109, 124, 124, 124)
    arrow(109, 31, 124, 31)
    arrow(247, 31, 276, 31)
    c.line(247, 124, 422, 124)
    arrow(422, 124, 422, 101)
    c.line(359, 31, 422, 31)
    arrow(422, 31, 422, 56)
    text(c, 300, 131, "early", MUTED, 9)
    text(c, 380, 18, "late", MUTED, 9)
    text(c, 318, 85, "Actual", RUST, 9, True, "center")
    text(c, 318, 73, "reference final", RUST, 9, True, "center")
    arrow(318, 68, 318, 52)
    c.showPage()
    c.save()


def thresholds() -> None:
    c = Canvas("cost.pdf", pagesize=(W, 146), invariant=1)
    c.setTitle("Independent draws needed for each target")
    start, unit = 133, 27
    for i in range(0, 11, 2):
        x = start + i*unit
        text(c, x, 3, str(i), MUTED, 9, at="center")
        c.setLineWidth(.45)
        c.setStrokeColor(HexColor(EDGE))
        c.line(x, 15, x, 121)
    text(c, start, 132, "Millions of independent observations", MUTED, 9, True)
    for y, goal, label, n, color in [
        (108, "10%", "All signs", 3_592_694, TEAL),
        (86, "", "Only Z", 5_767_873, RUST),
        (56, "5%", "All signs", 5_918_376, TEAL),
        (34, "", "Only Z", 9_501_627, RUST),
    ]:
        text(c, 1, y-5, goal, INK, 13, True)
        text(c, start-12, y-4, label, INK, 10, at="right")
        length = unit*n/1_000_000
        c.setFillColor(HexColor(color))
        c.rect(start, y-6, length, 12, fill=1, stroke=0)
        # Leave a clear background behind each value even on a major gridline.
        value = f"{n:,}"
        c.setFillColor(HexColor("#FFFFFF"))
        c.rect(start+length+4, y-6, c.stringWidth(value, "Helvetica-Bold", 10)+4, 13,
               fill=1, stroke=0)
        text(c, start+length+6, y-4, value, color, 10, True)
    c.showPage()
    c.save()


if __name__ == "__main__":
    diagram()
    thresholds()
