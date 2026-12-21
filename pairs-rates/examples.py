"""Exact sample space of the worked examples. Python 3.11+ standard library.

Run python3 -IB examples.py to print cell probabilities, and the differences of
all square-free moments for each contrast. Signs in order R,F2,F3,Y2,Y3 use
bits 0 through 4, with bit one for a positive sign. The same order is used
in Three/Cells.lean. All integrations are finite and deterministic.
"""
from __future__ import annotations

import json
import re
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

Law = tuple[Q, ...]
HALF = Q(1, 2)
SIGNS = (-1, 1)
N = 180224


def require(condition: bool, detail: str) -> None:
    if not condition:
        raise ValueError(detail)


def fractions(words: str) -> Law:
    return tuple(Q(word) for word in words.split())


def independent(e: Q, f: Q) -> Law:
    return (1-e)*(1-f), (1-e)*f, e*(1-f), e*f


def pairs(d: int, p: int, ref: int, r: Q, t: Q, u: Q) -> dict[tuple[int, int], Q]:
    """Integrate switch, baseline, copy and timing. Return final and pre-error reading."""
    out: dict[tuple[int, int], Q] = defaultdict(Q)
    for early, before, weight in [(p, d, r), (1, 1, (1-r)/2), (-1, -1, (1-r)/2)]:
        for final, prob in [(ref, t), (before, 1-t)]:
            out[final, early] += weight * prob * u
            out[final, final] += weight * prob * (1-u)
    return out


def raw(labels: str, switches: Law, copies: Law, timing: Law, noise: Law) -> Law:
    """Labels 0,1,2 name independent sources, 0 belonging to R."""
    require(labels in ("00", "01", "10", "11", "12"), "partition")
    require(all(0 < v < 1 for v in switches), "switches")
    require(all(0 <= v < 1 for v in copies), "copies")
    require(all(0 < v <= 1 for v in timing), "timing")
    require(min(noise) >= 0 and sum(noise) == 1 and len(noise) == 4, "error law")
    require(noise[0]+noise[1] != HALF and noise[0]+noise[2] != HALF, "zero gain")
    # Never combine the two changes to the main model.
    require(min(copies) == 0 or noise == independent(noise[2]+noise[3], noise[1]+noise[3]),
            "joint extension outside scope")
    law = [Q()] * 32
    x, a, b = switches
    i, j = map(int, labels)
    for d, h, k, ref in product(SIGNS, repeat=4):
        shared = (d, h, k)
        mass = ((1-x)/2 + (x if ref == d else 0)) / 8
        left = pairs(d, shared[i], ref, a, copies[0], timing[0])
        right = pairs(d, shared[j], ref, b, copies[1], timing[1])
        for ((f, y), u), ((g, z), v) in product(left.items(), right.items()):
            p = mass * u * v
            if not p:
                continue
            for (s, t), w in zip(product((1, -1), repeat=2), noise, strict=True):
                bits = sum((x0 == 1) << m for m, x0 in enumerate((ref, f, g, s*y, t*z)))
                law[bits] += p * w
    require(min(law) >= 0 and sum(law) == 1 and law == law[::-1], "law")
    return tuple(law)


def original(params: str) -> Law:
    x, a, b, t, u, v = fractions(params)
    gains = Q(1, 4)+u, Q(1, 4)+v
    return raw("11", (x, a, b), (t, Q()), (u/gains[0], v/gains[1]),
               independent((1-gains[0])/2, (1-gains[1])/2))


def reference(s: Q, t: Q, extra: Q = Q()) -> tuple[Law, Law]:
    rows = []
    for params in ("1/3 3/11 1/3 7/16 9/32 1/4", "1/2 2/11 1/2 1/3 1/4 9/32"):
        x, a, b, v, l, r = fractions(params)
        u, w = s*l, t*r
        q, h = Q(1, 4)+u, Q(1, 4)+w
        rows.append(raw("11", (x, a, b), (extra, v), (u/q, w/h), independent((1-q)/2, (1-h)/2)))
    return rows[0], rows[1]


def changed(part: str, r: str, t: str, u: str, pattern: str) -> Law:
    weights = fractions(pattern)
    table = tuple(v / sum(weights) for v in weights)
    return raw(part, fractions(r), fractions(t), fractions(u), table)


def swap(law: Law) -> Law:
    return tuple(law[(i & 1) | ((i & 10) << 1) | ((i & 20) >> 1)] for i in range(32))


def moment(law: Law, mask: int) -> Q:
    return sum(((-p if (mask & ~i).bit_count() % 2 else p)
                for i, p in enumerate(law)), Q())


def check_lean(a: Law, b: Law) -> None:
    src = Path(__file__).resolve().with_name("Three").joinpath("Cells.lean").read_text("utf-8")
    lines = re.findall(r"^  \| ([a-z, ]+) => \((\d+), (\d+)\)$", src, re.M)
    for i, ((bits, p, q), u, v) in enumerate(zip(lines, a, b, strict=True)):
        require(bits == ", ".join(str(bool(i & (1 << j))).lower() for j in range(5)), "ordering")
        require((u*N, v*N) == (int(p), int(q)), "count mismatch")


def run() -> dict[str, object]:
    a, b = reference(Q(1), Q(1))
    check_lean(a, b)
    require((moment(a, 27), moment(b, 27)) == (Q(166, 2816), Q(169, 2816)), "sign")
    require(a[0] < b[0] and a[1] > b[1] and a[3] == b[3] and a[11] == b[11], "strict loss")
    # Bit masks for products RF2YY, RF3YY and F2F3YY are 27, 29 and 30.
    raw_rows: dict[str, list[str]] = {}
    comparisons: dict[str, dict[str, str]] = {}

    def compare(label: str, p: Law, q: Law, expect: set[int] | None) -> dict[int, Q]:
        differences = {m: gap for m in range(32) if (gap := moment(q, m)-moment(p, m))}
        if expect is None:
            require(bool(differences) and all(m.bit_count() == 4 for m in differences), label)
        else:
            require(differences.keys() == expect, label)
        raw_rows[label+"-1"] = list(map(str, p))
        raw_rows[label+"-2"] = list(map(str, q))
        comparisons[label] = {str(m): str(v) for m, v in differences.items()}
        return differences

    for s, t in [(Q(1), Q(1)), (Q(1, 31), Q(2, 7)), (HALF, HALF)]:
        left, right = reference(s, t)
        gap = Q(3, 2816) * s * t
        changes = compare(f"A-B-{s}-{t}", left, right, {27, 29, 30})
        require(changes == {27: gap, 29: gap/4, 30: 3*gap/4}, "attenuation")
        require(min(*left, *right) >= Q(1, 512), "cell floor")
        require(sum(abs(x-y) for x, y in zip(left, right, strict=True)) == gap, "TV")
    c = original("1/3 3/5 1/2 3/8 1/3 1/3")
    d = original("1/2 4/5 1/3 1/6 1/2 1/4")
    e = original("1/2 1/4 1/2 1/7 7/18 1/2")
    for name, p, q, fixed in [("C-D", c, d, 27), ("swap", swap(c), swap(d), 29),
                              ("symmetric", e, swap(e), 30)]:
        diff = compare(name, p, q, None)
        require(fixed not in diff and diff.get(27, 0) != diff.get(29, 0), "contrast")
    r, u = "1/2 1/2 1/2", "1/2 1/2"
    # Raw reversal weights follow 00,01,10,11 in site order.
    compare("dependent-group", changed("12", r, "1/2 0", u, "9 3 3 1"),
            changed("11", r, "1/2 0", u, "17 7 7 1"), None)
    z = changed("11", r, "0 0", u, "5 3 3 1")
    compare("zero-group", z, changed("12", r, "0 0", u, "5 3 3 1"), set())
    compare("zero-rates", z, changed("11", "1/3 1/3 3/4", "5/32 0", "8/17 2/3", "49 22 32 5"), set())
    compare("interior", changed("11", "1/2 1/2 12/67", "1/3 0", "3/4 19/74", "441 219 147 73"),
            changed("11", "2/3 2/3 9/67", "1/10 0", "10/13 19/77", "7129 3601 2141 1049"), {30})
    compare("two-mixed", changed("01", r, "1/4 0", "1 1", "1 0 0 0"),
            changed("01", "1/3 3/4 1/3", "1/4 5/32", "1 1", "17 1 0 0"), set())
    compare("two-split", changed("12", r, "1/4 1/4", u, "1 0 0 0"),
            changed("12", "3/5 5/9 5/11", "5/32 29/128", "1/2 8/17", "35 1 0 0"), set())
    compare("two-shared", *reference(Q(1), Q(1), Q(1, 4)), None)
    return {"moment_changes": comparisons, "probabilities": raw_rows}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
