"""Compare the manuscript tables with exact examples and deterministic risk intervals.

Standard library only. This does not check the mathematical text, PDF glyphs or Lean.
Use build.py separately for the proof and render.py for the reading copy.
"""
from __future__ import annotations

import ast
import hashlib
import json
import re
import runpy
from fractions import Fraction as Q
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def read(name: str) -> str:
    return (HERE / name).read_text(encoding="utf-8")


def numeric_rows(region: str) -> list[list[int]]:
    result: list[list[int]] = []
    for row in region.splitlines():
        if re.match(r"^\s*(A|B|Cell) *&", row):
            items = row.split(r"\\")[0].split("&")[1:]
            result.append([int(x) for x in items])
    return result


def check_parameters(tex: str, examples: dict[str, Any], model: dict[str, Any]) -> None:
    """Recompute the entire 32-cell law for each row of the printed parameter table."""
    page = tex.split(r"\partpage{examples}")[1].split(r"\partpage{risk}")[0]
    require(r"shared outsiders, $\sigma_i=1$ and $c_i=1/4$" in page, "base channel")
    header = r"& $x$ & $r_2$ & $r_3$ & $t_2$ & $t_3$ & $d_2$ & $d_3$\\\midrule"
    require(page.count(header) == 1, "parameter header")
    region = page.split(header)[1].split(r"\bottomrule")[0]
    rows = [line.strip() for line in region.splitlines() if line.strip() not in ("", r"\midrule")]
    keys = ["A-B-1-1-1", "A-B-1-1-2", "C-D-1", "C-D-2", "symmetric-1"]
    require(len(rows) == 5, "parameter rows")
    for row, label, key in zip(rows, "ABCDS", keys, strict=True):
        cells = [v.strip() for v in row.removesuffix(r"\\").split("&")]
        require(row.endswith(r"\\") and len(cells) == 8 and cells[0] == label
                and all(re.fullmatch(r"\$\d+(?:/[1-9]\d*)?\$", v) for v in cells[1:]),
                "parameter syntax "+label)
        x, r, s, a, b, u, v = [Q(item[1:-1]) for item in cells[1:]]
        q, h = Q(1, 4)+u, Q(1, 4)+v
        require(all(0 < p < 1 for p in (x, r, s)) and 0 <= a < 1 and 0 <= b < 1
                and a*b == 0 and 0 < u < q <= 1 and 0 < v < h <= 1,
                "parameter domain "+label)
        law = model["raw"]("11", (x, r, s), (a, b), (u/q, v/h),
                           model["independent"]((1-q)/2, (1-h)/2))
        require(list(law) == [Q(z) for z in examples["probabilities"][key]],
                "parameter law "+label)


def check_examples(tex: str, examples: dict[str, Any]) -> None:
    cells = examples["probabilities"]
    laws = [[Q(p) * 180224 for p in cells["A-B-1-1-"+i]] for i in ("1", "2")]
    require(all(p.denominator == 1 for law in laws for p in law), "count denominator")
    counts = [[int(p) for p in law] for law in laws]
    expected = []
    for k in (0, 8):
        expected.append(list(range(k, k+8)))
        expected.extend(law[k:k+8] for law in counts)
    require(numeric_rows(tex.split(r"\partpage{replay}")[1]) == expected, "half-table")
    region = tex.split(r"\partpage{risk}")[1].split(r"\partpage{budget}")[0]
    pair_rows = numeric_rows(region.replace(r"\text{Cell}", "Cell").replace(
        r"\text{A}", "A").replace(r"\text{B}", "B"))
    order = [0, 11, 3, 1]
    require(pair_rows == [order] + [[law[i] for i in order] for law in counts], "strict loss example")
    require(all((i & 27).bit_count() % 2 == j % 2 for j, i in enumerate(order)), "sign sequence")
    for law, num in zip(counts, (2982, 2985), strict=True):
        require(sum(v for i, v in enumerate(law) if (i & 27).bit_count() % 2 == 0)*5632
                == 180224*num, "sign probability")
    require(examples["moment_changes"]["C-D"] == {"29": "1/180", "30": "1/180"}
            and examples["moment_changes"]["symmetric"] == {"27": "-1/576", "29": "1/576"},
            "coordinate witnesses")
    require("166/2816" in tex and "169/2816" in tex and "3st/2816" in tex, "example markers")
    for gap in ("1/180", "1/576", "45/22528", r"13\Delta^2/256"):
        require(gap in tex, "physical or attenuation marker " + gap)


def check_costs(tex: str, risks: dict[str, Any], figures: str) -> None:
    rows = re.findall(r"^(All signs|Only \$Z\$) & (10|5)\\% & ([\d.]+) & "
                      r"\\textbf\{([\d,]+)\} & ([\d.]+)\\\\$", tex, re.M)
    require(len(rows) == 4, "four risk comparisons")
    seen = set()
    numbers = []
    for label, target, lo, n, hi in rows:
        key = ("vector" if label == "All signs" else "fourth_product", str(Q(int(target), 100)))
        require(key not in seen, "repeated endpoint")
        seen.add(key)
        result = risks["risk"][key[0]][key[1]]
        require(n == f"{result['n']:,}", "first passing integer")
        require(Q(result["predecessor"][0]) > Q(lo) > Q(key[1])
                > Q(hi) > Q(result["sufficient"][1]), "uncertified comparison")
        numbers.append(result["n"])
    chart = []
    for node in ast.walk(ast.parse(figures)):
        if isinstance(node, ast.Tuple) and len(node.elts) == 5 and all(
                isinstance(e, ast.Constant) for e in node.elts[:4]):
            chart.append(tuple(ast.literal_eval(e) for e in node.elts[:4]))
    require(chart == [(108, "10%", "All signs", numbers[0]),
                      (86, "", "Only Z", numbers[2]),
                      (56, "5%", "All signs", numbers[1]),
                      (34, "", "Only Z", numbers[3])], "bar chart labels or values")
    require(f"{numbers[1]:,}" in tex.split(r"\partpage{experiment}")[0], "abstract")
    require(risks["coverage_blocks"] == 23 and "in 23 ranges" in tex, "phase ranges")


def main() -> None:
    tex = read("paper.tex")
    model = runpy.run_path(str(HERE / "examples.py"))
    examples = model["run"]()
    check_parameters(tex, examples, model)
    routines = runpy.run_path(str(HERE / "endpoints.py"))
    risks = routines["run"]()
    check_examples(tex, examples)
    check_costs(tex, risks, read("figures.py"))
    # B contributes its lower binomial tail. Check the reported conditional exception.
    n = risks["risk"]["fourth_product"]["1/20"]["n"]
    a, b = routines["log_ratio"](2650, 2647), routines["log_ratio"](2985, 2982)
    cutoff = a.ratio(n, 1) / (a+b)
    k = cutoff.l // routines["S"] + 1
    require(k == 5033400 and "5{,}033{,}400" in tex and cutoff.h < k*routines["S"], "threshold count")
    conditional = routines["binomial"](n, k, 2985 * 32)[0].show()
    require(Q("0.0500175087") < Q(conditional[0]) <= Q(conditional[1]) < Q("0.0500175088")
            and all(value in tex for value in ("0.0500175087", "0.0500175088")), "B risk")
    for name, value in (("examples.py", examples), ("endpoints.py", risks)):
        output = (json.dumps(value, indent=2) + "\n").encode("utf-8")
        print(name, hashlib.sha256(output).hexdigest())
    print("Choose B at", k, "or more positive products out of", n)
    print("P(error | B) at product n =", n, "is in", *conditional)
    print("Checked five parameter rows, both count tables, four threshold rows, four bars and the conditional error.")


if __name__ == "__main__":
    main()
