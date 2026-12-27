"""Rational stress tests of the timing-floor inequality. No fitted observations."""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from typing import Any

from .calculate import (
    HALF, HERE, PLAIN, QTR, Vector, cells, cross, deviations, require, table,
)
from .inverse import Assumption, candidates

SCALES = tuple(Q(1, d) for d in (8, 16, 100, 10000, 10**12))


def invert(B: Q, G: Q, C: Q, w: Q, z: Q) -> Vector:
    """Solve the physical equations for two assigned weights."""
    x = (C - w*z)/(C + w*z)
    r, s = w/(1-x), z/(1-x)
    a, b = 1 - B - w + r, 1 - G - z + s
    result = x, r/a, s/b, 1-a, 1-b
    require(all(0 < t < 1 for t in result), "boundary physical input")
    return result


def transfer(k: Q, u: Q, v: Q) -> tuple[Vector, Vector]:
    """Independent times on the left, independent errors on the right."""
    d = u + v - 2*u*v
    a, b, z = (1 + (k-1)*w for w in (u, v, d))
    r, s, e = k*u/a, k*v/b, k*d/z
    return ((u, v, u*v, QTR, QTR, a*b/(16*z)),
            (r, s, (r+s-e)/2, a/4, b/4, a*b/16))


def check(B: Q, G: Q, C: Q, z: Q, w: Q, h: Q, u: Q, v: Q) -> dict[str, Any]:
    """Check both sides and the nonlinear diameter bound without floating point."""
    p, r = invert(B, G, C, w, z), invert(B, G, C, h, z)
    k = (1-B-w)/(1-B-h)
    lft, rhs = transfer(k, u, v)
    a = cross(p, lft, PLAIN)
    require(a == cross(r, rhs, PLAIN), "different local panels")
    require(a.left.B == B and a.right.B == G and a.C == C, "final law")
    assignments: tuple[tuple[Assumption, Vector], ...] = (("timing", p), ("errors", r))
    for kind, rates in assignments:
        sol = candidates(a, kind, "timing")
        require(len(sol) == 1 and sol[0].physical(a) == rates, "incorrect inverse")
    err, timing = deviations(lft), deviations(rhs)
    require(err[0] == 0 and timing[1] == 0, "calibration")
    delta, eta = timing[0], err[1]
    m = max(u, v, *rhs[:2])
    require(eta <= delta < 1, "tolerance")
    require(2*delta >= m*(1-min(k, 1/k)**2), "local converse")
    gap, P = abs(p[0] - r[0]), (1-B)*(1-G)
    # gap <= 2*P*(1-a)/(C+P*(1-a)), a = sqrt(max(0,1-2*delta/m)).
    limit = 1 - C*gap / (P*(2-gap))
    require(limit >= 0 and limit**2 >= max(Q(), 1-2*delta/m), "diameter bound")
    return {"reference": (p[0], r[0]), "gap": gap, "covariance": C, "ratio": k,
            "early_max": m, "timing": delta, "error": eta,
            "coefficient": gap*QTR*C/(delta*P), "left": lft, "right": rhs,
            "min_cell": min(min(t.values()) for t in table(a).values()),
            "panels": cells(a)}


def families(t: Q) -> dict[str, Any]:
    """Four distinct limits. The last uses the declared early floor m=1/4."""
    p = check(HALF, HALF, Q(1, 8), QTR, QTR, Q(1, 6), HALF, t)
    u, v, both = p["right"][:3]
    squared = (both - u*v)**2/(u*v*(1-u)*(1-v))
    require(squared == t/(64*(1-t)), "correlation")
    require(p["timing"] == Q(1, 6) and p["error"] == t/36, "relative departure")
    require(both/(u*v) == Q(7, 6) and p["gap"] == Q(1, 6), "asymmetric alternative")
    p["correlation_squared"] = squared
    c = check(HALF, HALF, t, QTR, 2*t, 4*t/3, HALF, HALF)
    require(c["timing"] == 2*t/(3*(1-4*t)) and c["gap"] == Q(1, 6), "small covariance")
    f = check(HALF, HALF, Q(1, 8), QTR, QTR, (1-t)/4, HALF, HALF)
    require(f["timing"] == t/2 and f["gap"] == 4*t/(3*(3-t)), "linear dependence")
    require(min(c["min_cell"], f["min_cell"]) > Q(1, 96), "observed margins")
    s = check(HALF, 1-t, t*t, t*(1-t), t*t, 3*t*t/(2+2*t*t), QTR, t)
    require(s["ratio"] == 1+t*t and s["timing"] < t*t, "leading coefficient")
    require(min(s["left"][0], s["right"][0]) >= QTR, "declared early floor")
    return {"t": t, "pearson": p, "shrinking": c, "fixed": f, "sharp": s}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = {"floor_for_coefficient": QTR, "comparisons": [families(t) for t in SCALES]}
    out = json.dumps(result, indent=2, default=str) + "\n"
    if args.check:
        require(out.encode() == (HERE / "stability.json").read_bytes(), "different exact replay")
        print("Matched 20 stability comparisons, 40 designs and both source partitions.")
    else:
        print(out, end="")


if __name__ == "__main__":
    main()
