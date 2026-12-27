"""Independent comparison of parity tables with the primitive count.

Run python3 -IB check.py in the enclosing directory.
No historical inputs, downloads, sampling, numerical roots or tuning.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from typing import Any

from . import direct
from .inverse import (
    Local, Observed, Panels, SIGNS, Table, candidates, read_panels,
)
from .projection import attainable, bracket

HERE = Path(__file__).resolve().parent
DIRECT = HERE / "direct.py"
Vector = tuple[Q, ...]
HALF, ONE, QTR = Q(1, 2), Q(1), Q(1, 4)
ORIGIN = (Q(1, 3), Q(3, 5), Q(3, 5), Q(3, 8), Q(3, 8))
PLAIN = (HALF, HALF, QTR, QTR, QTR, Q(1, 16))
SCALES = (HALF, Q(1, 10), Q(1, 100), Q(1, 10**6), Q(1, 10**20))
TARGETS = (Q(1, 3), Q(5, 11), Q(1, 2), Q(3, 5))


def require(condition: bool, why: str) -> None:
    if not condition:
        raise ArithmeticError(why)


def physical(s: Q, t: Q) -> Vector:
    """Closed example with B2=B3=1/2 and C=1/8."""
    w, v = HALF - s, HALF - t
    ratio = 8 * w * v
    x = (1 - ratio) / (1 + ratio)
    a, b = w / (1 - x), v / (1 - x)
    return x, a / (s + a), b / (t + b), 1 - s - a, 1 - t - b


def twins(k: Q, e: Q, *, both: bool = False) -> tuple[Vector, Vector]:
    """Match retention s to s/k. 'both' uses both independences vs neither."""
    h = 1 - (1 - k) * e
    z = 1 - (1 - k) * 2 * e * (1 - e)
    v = k * e / h
    kappa = QTR**2 * (1 if both else h**2 / z)
    return ((e, e, e**2, QTR, QTR, kappa),
            (v, v, v - k * e * (1 - e) / z, QTR * h, QTR * h, kappa * z))


def deviations(pair: Vector) -> tuple[Q, Q]:
    """Largest relative deviation from that pair's own product, cellwise."""
    u, v, p, q, r, k = pair
    td = abs(p - u * v) / (min(u, 1 - u) * min(v, 1 - v))
    ed = abs(k - q * r) / ((1 - q) * (1 - r))
    return td, ed


def table(obs: Observed) -> Panels:
    """Reconstitute all cells from parity coefficients."""
    A, B, C = obs.left.B, obs.right.B, obs.C
    final: Table = {(r, f, g): (1 + A * r * f + B * r * g + (C + A * B) * f * g) / 8
             for r, f, g in product(SIGNS, repeat=3)}

    def local(y: Local) -> Table:
        b, c, d, a, e, T, V = y
        return {(r, f, i, j): (1 + b * r * f + b * r * (c * i + d * j)
                               + f * ((c + a) * i + (d + e) * j)
                               + (T + V) * i * j + b * T * r * f * i * j) / 16
                for r, f, i, j in product(SIGNS, repeat=4)}

    return {"final": final, "site2": local(obs.left), "site3": local(obs.right)}


def moments(rates: Vector, second: Vector, third: Vector) -> Observed:
    """From rates, without the sign enumerator."""
    x, r2, r3, t2, t3 = rates

    def local(r: Q, t: Q, readings: Vector) -> Local:
        u, v, p, q, z, k = readings
        s, d = (1 - t) * (1 - r), u + v - 2 * p
        return Local(t + x * (1 - t) * r, q * (1 - u), z * (1 - v),
                     q * u * s, z * v * s, k * (1 - d), s * k * d)

    return Observed(local(r2, t2, second), local(r3, t3, third),
                    (1 - x**2) * (1 - t2) * (1 - t3) * r2 * r3)


def cross(rates: Vector, second: Vector, third: Vector) -> Observed:
    obs = moments(rates, second, third)
    result = table(obs)
    for shared in (False, True):
        counts = direct.panels(rates, second, third, shared=shared)
        require(counts == result, "labelled enumeration")
        require(read_panels(counts) == obs, "moment inversion")
    require(attainable(obs, rates[0]), "true reference excluded")
    return obs


def cells(obs: Observed) -> dict[str, dict[str, str]]:
    return {key: {"".join("+" if x > 0 else "-" for x in z): str(m) for z, m in tab.items()}
            for key, tab in table(obs).items()}


def four(e: Q) -> dict[str, Any]:
    second, third = twins(Q(3, 4), e), twins(Q(4, 5), e)
    summary: list[Observed] = []
    designs = []
    for i, j in product(range(2), repeat=2):
        rates = physical((QTR, Q(1, 3))[i], (QTR, Q(5, 16))[j])
        u, v = second[i], third[j]
        obs = cross(rates, u, v)
        summary.append(obs)
        answers = candidates(obs, "errors" if i else "timing", "errors" if j else "timing")
        require(len(answers) == 1 and answers[0].physical(obs) == rates, "named rates")
        require(answers[0].left.channel() == u and answers[0].right.channel() == v, "channels")
        designs.append({"physical": rates, "site2": u, "site3": v})
    require(len(set(summary)) == 1, "rivals differ")
    obs = summary[0]
    all_four = candidates(obs, "either", "either")
    recovered = tuple(sorted(a.physical(obs)[0] for a in all_four))
    require(recovered == TARGETS, "missing disjunctive vector")
    require(all(sum(answer.compare_reference(obs, x) == 0 for answer in all_four) == 1
                for x in TARGETS), "reference comparator")
    floor = min(x for tab in table(obs).values() for x in tab.values())
    require(floor > Q(1, 96), "observed margin")
    drifts = [deviations(panel) for panel in (*second, *third)]
    require(all(d < e and g < e**2 for d, g in drifts), "relative pair margins")
    return {"early": e, "rates": recovered, "panels": cells(obs), "min_cell": floor,
            "max_timing": max(d for d, _ in drifts), "max_error": max(g for _, g in drifts),
            "psi": [obs.left.psi, obs.right.psi], "inputs": designs}


def worst_case(k2: Q, k3: Q, e: Q) -> dict[str, Any]:
    """Exercise both signs of the timing association in the general construction."""
    q, r = twins(k2, e), twins(k3, e)
    law = cross(ORIGIN, q[0], r[0])
    alt = physical(QTR / k2, QTR / k3)
    require(law == cross(alt, q[1], r[1]), "generalized matching failed")
    return {"ratios": [k2, k3], "early": e, "alternative": alt, "x": [ORIGIN[0], alt[0]],
            "max_relative_deviation": max(max(deviations(a)) for a in q + r),
            "psi": [law.left.psi, law.right.psi], "panels": cells(law)}


def boundary(b: Q, p: Q) -> dict[str, Any]:
    d = HALF - 2 * p
    v = (1 + b) / (4 + b)
    delta = (1 + b) * d / (1 + b * d)
    a = (QTR, QTR, p, QTR, QTR, QTR**2)
    q = QTR * (1 + b / 4)
    c = (v, v, v - delta / 2, q, q, QTR**2 * (1 + b * d))
    alt = physical(QTR / (1 + b), QTR)
    obs = cross(ORIGIN, a, PLAIN)
    require(obs == cross(alt, c, PLAIN), "boundary mismatch")
    require(alt[0] == 1 / (3 + 4 * b), "physical gap")
    gap = 1 - c[5] / q**2
    require(gap == (b**2 + 32 * b * p) / (4 + b)**2, "sensitivity identity")
    return {"b": b, "p11": p, "rates": [ORIGIN, alt], "site2": [a, c],
            "relative_gap": gap, "panels": cells(obs)}


def projection() -> dict[str, Any]:
    e = HALF
    left, right = twins(Q(3, 4), e)[0], twins(Q(4, 5), e)[0]
    obs = moments(ORIGIN, left, right)
    limits = bracket(obs, Q(1, 3), 48)
    lo, a, b, hi = limits
    require(lo == 0 < a <= min(TARGETS) and max(TARGETS) <= b < hi < 1, "projection bracket")
    require(3 * b**2 < 2 < 3 * hi**2, "physical copy limit")
    require(not attainable(obs, lo) and not attainable(obs, hi), "outer brackets")
    require(attainable(obs, a) and attainable(obs, b), "inner brackets")
    return {"early": e, "brackets": limits, "witness": Q(1, 3), "bits": 48}


def calculate() -> dict[str, Any]:
    return {"case": "paired-readings", "direct_sha256": sha256(DIRECT.read_bytes()).hexdigest(),
            "four": [four(e) for e in SCALES],
            "general": [worst_case(k, j, Q(1, 100)) for k, j in
                        ((Q(6, 5), Q(3, 4)), (Q(5, 4), Q(6, 5)), (ONE, ONE))],
            "boundary": [boundary(b, p) for b in (HALF, Q(1, 10), Q(1, 1000), Q(1, 10**10))
                         for p in (Q(), b**2 / 32)],
            "projection": projection()}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = json.dumps(calculate(), indent=2, default=str) + "\n"
    if args.check:
        if output.encode() != (HERE / "results.json").read_bytes():
            raise ValueError("paired measurement replay mismatch")
        print("Matched five scales, three generalizations, eight boundary cases and projection.")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
