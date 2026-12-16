"""Render the nine sections of REPORT.md with ReportLab 4.4.9.

The numerical illustrations use only the proved table and the two agreement
differences. This optional typesetting step is independent of proof checking.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction as Q
import os
from html import escape
from io import BytesIO
from pathlib import Path
import re

from reportlab.graphics import renderPDF, renderSVG
from reportlab.graphics.shapes import Drawing, Line, Rect, String
from reportlab.lib.colors import HexColor, white
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/Shagai/DeepRoots"
WIDTH, HEIGHT = A4
W = 486
LEFT = (WIDTH - W) / 2
INK = HexColor("#162E31")
TEAL = HexColor("#006455")
FAINT = HexColor("#EDF5F2")
PAPER = HexColor("#FCFBF7")
RUST = HexColor("#A24225")
MUTE = HexColor("#4D6364")
LINE = HexColor("#B0C8C2")


def label(
    d: Drawing,
    x: float,
    y: float,
    s: str,
    align: str = "middle",
    color: object = INK,
    bold: bool = False,
    size: float = 9,
) -> None:
    font = "Helvetica-Bold" if bold else "Helvetica"
    d.add(
        String(x, y, s, fontName=font, fontSize=size, fillColor=color, textAnchor=align)
    )


def mass() -> Drawing:
    table = (ROOT / "DeepRoots/Table.lean").read_text(encoding="utf-8")
    rows = re.findall(r"\| \(([a-z, ]+)\) => (\d+)", table)
    values = {tuple(s.split(", ")): int(n) for s, n in rows}
    words = [format(i, "05b") for i in range(32)]
    nums = [values[tuple("true" if b == "1" else "false" for b in w)] for w in words]
    if len(rows) != 32 or sum(nums) != 153600 or nums != nums[::-1]:
        raise ValueError("Check the word table")
    d = Drawing(W, 170)
    d.add(Rect(0, 0, W, d.height, fillColor=white, strokeColor=None))
    label(d, 11, 151, "Probability of each final pattern", "start", TEAL, True, 10)
    d.add(Line(309, 154, 333, 154, strokeColor=RUST, strokeDashArray=[4, 2]))
    label(d, W - 10, 151, "Independent fair bits (3.125%)", "end", RUST)
    x0, step, y0, scale = 37, 13.5, 26, 525
    for tick in (0, 5, 10, 15, 20):
        y = y0 + scale * tick / 100
        label(d, x0 - 4, y - 3, f"{tick}%", "end", MUTE)
        d.add(Line(x0, y, x0 + 32 * step, y, strokeColor=LINE, strokeWidth=0.45))
    for i, n in enumerate(nums):
        center = x0 + (i + 0.5) * step
        d.add(
            Rect(
                center - 5, y0, 10, scale * n / 153600, fillColor=TEAL, strokeColor=None
            )
        )
        if i in (0, 4, 8, 12, 16, 20, 24, 28, 31):
            label(d, center, 10, words[i], color=MUTE)
    y = y0 + scale / 32
    d.add(
        Line(
            x0,
            y,
            x0 + 32 * step,
            y,
            strokeColor=RUST,
            strokeDashArray=[4, 2],
            strokeWidth=1.2,
        )
    )
    return d


def quality() -> Drawing:
    d = Drawing(W, 152)
    d.add(Rect(0, 0, W, d.height, fillColor=white, strokeColor=None))
    label(
        d,
        85,
        134,
        "Probability of reading the earlier state (u)",
        "start",
        TEAL,
        True,
        10,
    )
    label(d, 12, 113, "Error (e)", "start", MUTE, True)
    for i in range(5):
        label(d, 120 + 80 * i, 113, f"{25 * i}%", bold=True)
    colors = ["#E9EDEB", "#C9E8DF", "#99D5C4", "#55B19D", "#117B6A", "#005848"]
    for row, err in enumerate((0, 10, 25, 50)):
        y = 82 - 24 * row
        label(d, 46, y + 8, f"{err}%", "end", MUTE, True)
        for col in range(5):
            # Percentage points. Round exact half-ties up to two decimals.
            gap = 15 * Q(col, 4) * abs(1 - 2 * Q(err, 100))
            hundredths = int(100 * gap + Q(1, 2))
            s = f"{hundredths / 100:.2f}".rstrip("0").rstrip(".")
            index = 0 if gap == 0 else 1 + min(4, int(gap // 3))
            x = 81 + 80 * col
            d.add(
                Rect(x, y, 78, 22, fillColor=HexColor(colors[index]), strokeColor=None)
            )
            label(
                d,
                x + 39,
                y + 7,
                s,
                color=INK if index < 4 else white,
                bold=True,
                size=10,
            )
    return d


def link(target: str) -> str:
    return target if target.startswith("https://") else REPO + "/blob/main/" + target


def inline(text: str, size: float) -> str:
    text = escape(text, quote=False)
    text = re.sub(r"\*\*(.*?)\*\*", r"<b>\1</b>", text)
    text = re.sub(
        r"`([^`]+)`", rf'<font name="Courier-Bold" size="{size * 0.86}">\1</font>', text
    )
    text = re.sub(
        r"\[([^]]+)\]\(([^)]+)\)",
        lambda m: f'<link href="{link(m[2])}" color="#006455"><u>{m[1]}</u></link>',
        text,
    )
    text = text.replace("−", "-").replace("≤", "&le;").replace("E_P", "E<sub>P</sub>")
    return text.translate(
        {ord(c): f"<sub>{s}</sub>" for c, s in zip("ᵢ₁₂₃₄₅", "i12345", strict=True)}
    )


def para(
    s: str,
    size: float,
    font: str = "Times-Roman",
    color: object = INK,
    leading: float = 1.32,
) -> Paragraph:
    style = ParagraphStyle(
        "main", fontName=font, fontSize=size, textColor=color, leading=size * leading
    )
    return Paragraph(inline(s, size), style)


def table(c: Canvas, block: str, y: float) -> float:
    lines = block.splitlines()
    rows = [[col.strip() for col in line.strip("|").split("|")] for line in lines]
    if not all(x == "---" for x in rows.pop(1)):
        raise ValueError("Malformed table")
    widths = {
        "Source group": [132, 104, 250],
        "1": [103, 51, 51, 51, 51, 51, 128],
        "Earlier snapshot": [77, 124, 166, 119],
        "Earlier 2 agrees with final 1": [76, 205, 205],
        "H1": [243, 58, 58, 58, 69],
    }[rows[0][1]]
    if sum(widths) != W:
        raise ValueError("Table widths")
    for i, row in enumerate(rows):
        items = []
        for j, (text, w) in enumerate(zip(row, widths, strict=True)):
            face = "Helvetica-Bold" if i == 0 or j == 0 else "Helvetica"
            if i and re.fullmatch("[01]{5}", text):
                face = "Courier-Bold"
            p = para(
                text, 9.7 if i == 0 else 10.4, face, white if i == 0 else INK, 1.24
            )
            items.append((p, w, p.wrap(w - 14, HEIGHT)[1]))
        h = max(v for _, _, v in items) + 12
        c.setFillColor(TEAL if i == 0 else FAINT if i % 2 else white)
        c.rect(LEFT, y - h, W, h, fill=1, stroke=0)
        x = LEFT
        for p, w, ht in items:
            p.drawOn(c, x + 7, y - (h + ht) / 2 + 0.5)
            x += w
        y -= h
    return y - 13


def frame(c: Canvas, n: int, pages: int) -> None:
    c.setFillColor(PAPER)
    c.rect(0, 0, WIDTH, HEIGHT, fill=1, stroke=0)
    c.setStrokeColor(TEAL)
    c.setLineWidth(1.1)
    for i in range(5):
        x = LEFT + 3 + 4 * i
        y = HEIGHT - 33 + (i % 2) * 3
        c.line(x, y, LEFT + 11, HEIGHT - 43)
        c.setFillColor(RUST if i == 2 else TEAL)
        c.circle(x, y, 1.6, fill=1, stroke=0)
    c.setFillColor(TEAL)
    c.setFont("Helvetica-Bold", 10)
    c.drawString(LEFT + 31, HEIGHT - 41, "DEEPROOTS")
    c.setFont("Helvetica", 9)
    c.drawRightString(
        LEFT + W,
        HEIGHT - 41,
        "MATHEMATICAL NOTE  01    /    REVISED    /    16 DEC 2026",
    )
    c.setStrokeColor(LINE)
    c.setLineWidth(0.65)
    c.line(LEFT, HEIGHT - 56, LEFT + W, HEIGHT - 56)
    c.line(LEFT, 47, LEFT + W, 47)
    c.setFillColor(MUTE)
    c.setFont("Helvetica", 9)
    c.drawString(LEFT, 30, "github.com/Shagai/DeepRoots")
    c.linkURL(REPO, (LEFT, 25, LEFT + 128, 40), relative=0, thickness=0)
    c.drawRightString(LEFT + W, 30, f"LEAN 4.28.0      /      {n:02}   OF   {pages:02}")


def body(
    c: Canvas,
    n: int,
    title: str,
    subtitle: str,
    section: str,
    art: dict[str, Drawing],
    size: float,
) -> float:
    head, *blocks = section.strip().split("\n\n")
    if not head.startswith(f"{n}. "):
        raise ValueError(head)
    name = head.split(". ", 1)[1]
    c.bookmarkPage(f"part{n}")
    c.addOutlineEntry(name, f"part{n}")
    y = HEIGHT - 74
    if n == 1:
        c.setFillColor(INK)
        c.setFont("Times-Bold", 33)
        c.drawString(LEFT, y - 26, title)
        c.setFillColor(TEAL)
        c.setFont("Times-Italic", 17)
        c.drawString(LEFT, y - 50, subtitle)
        y -= 86
        c.setFont("Helvetica-Bold", 12)
        c.drawString(LEFT, y, name)
        y -= 10
    else:
        c.setFillColor(RUST)
        c.setFont("Helvetica-Bold", 13)
        c.drawString(LEFT, y - 20, f"{n:02}")
        c.setFillColor(INK)
        c.setFont("Times-Bold", 24)
        if c.stringWidth(name, "Times-Bold", 24) > W - 29:
            raise ValueError(name)
        c.drawString(LEFT + 29, y - 21, name)
        y -= 42
    for i, block in enumerate(blocks):
        if block.startswith("|"):
            y = table(c, block, y)
            continue
        if block.startswith("!["):
            fig = art[block.split("(figures/")[1].split(".svg)")[0]]
            y -= fig.height
            renderPDF.draw(fig, c, LEFT, y)
            y -= 8
            continue
        if block.startswith("```sh"):
            lines = block.splitlines()[1:-1]
            h = len(lines) * 16 + 18
            c.setFillColor(INK)
            c.rect(LEFT, y - h, W, h, fill=1, stroke=0)
            c.setFillColor(white)
            c.setFont("Courier", 11)
            for j, s in enumerate(lines):
                c.drawString(LEFT + 14, y - 20 - j * 16, s)
            y -= h + 11
            continue
        if block.startswith("### "):
            if i > 0:
                y -= 4
            p = para(block[4:], 13.0, "Helvetica-Bold", TEAL)
            ht = p.wrap(W, HEIGHT)[1]
            p.drawOn(c, LEFT, y - ht)
            y -= ht + 4
            continue
        if block.startswith("> "):
            p = para(block[2:], 12.1 if n in (3, 4, 6) else size + 0.4, color=INK)
            ht = p.wrap(W - 32, HEIGHT)[1]
            c.setFillColor(FAINT)
            c.rect(LEFT, y - ht - 22, W, ht + 22, fill=1, stroke=0)
            c.setFillColor(TEAL)
            c.rect(LEFT, y - ht - 22, 3, ht + 22, fill=1, stroke=0)
            p.drawOn(c, LEFT + 15, y - ht - 10)
            y -= ht + 34
            continue
        if block.startswith("**Lean "):
            y -= 3
            c.setStrokeColor(LINE)
            c.line(LEFT, y, LEFT + W, y)
            y -= 9
            p = para(block, 10.1, "Helvetica", MUTE)
        elif block.startswith("**Figure "):
            p = para(block, 10, "Helvetica", MUTE)
        else:
            p = para(block, size)
        ht = p.wrap(W, HEIGHT)[1]
        p.drawOn(c, LEFT, y - ht)
        y -= ht + size * 0.83
    return float(y + size * 0.83)


def report(art: dict[str, Drawing]) -> bytes:
    text = (ROOT / "REPORT.md").read_text(encoding="utf-8")
    front, *sections = text.split("\n## ")
    title, subtitle, _ = front.strip().split("\n\n")
    title, subtitle = title.removeprefix("# "), subtitle.strip("*")
    if len(sections) != 9:
        raise ValueError("Expected nine sections")
    # Use the note's issue date as the reproducible PDF timestamp.
    issue = datetime(2026, 12, 16, tzinfo=timezone.utc)
    os.environ["SOURCE_DATE_EPOCH"] = str(int(issue.timestamp()))
    out = BytesIO()
    c = Canvas(out, pagesize=A4, pageCompression=1, invariant=1)
    c.setTitle(title)
    c.setAuthor("DeepRoots")
    c.setSubject(subtitle)
    c.setCreator("DeepRoots / scripts/render_report.py")
    sizes = [12.0, 12.4, 11.9, 11.4, 12.4, 12.0, 11.7, 11.8, 10.8]
    overflow = False
    for n, (section, size) in enumerate(zip(sections, sizes, strict=True), 1):
        frame(c, n, len(sections))
        bottom = body(c, n, title, subtitle, section, art, size)
        print(f"Page {n} ends {bottom - 47:.1f} pt above the footer")
        if bottom < 57:
            overflow = True
        c.showPage()
    c.save()
    if overflow:
        raise ValueError("Report page overflow")
    return out.getvalue()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="Check bytes without writing"
    )
    args = parser.parse_args()
    art = {"mass": mass(), "quality": quality()}
    files = {"report.pdf": report(art)}
    names = {
        "mass": "Distribution of final patterns",
        "quality": "Smallest separation of the three agreement pairs",
    }
    for key, fig in art.items():
        xml = renderSVG.drawToString(fig).replace(
            "<title>...</title>", f"<title>{names[key]}</title>"
        )
        xml = xml.replace(
            "<desc>...</desc>", "<desc>See the caption in REPORT.md.</desc>"
        )
        files[f"figures/{key}.svg"] = xml.encode("utf-8")
    for name, data in files.items():
        path = ROOT / name
        if args.check:
            if path.read_bytes() != data:
                raise ValueError(f"Different output: {name}")
        else:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
        print(f"{name} ({len(data)} bytes)")


if __name__ == "__main__":
    main()
