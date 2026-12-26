"""Exact rational brackets for the continuous family in the paper.

At the anchor the complete parameters are rational. For other p we report
outward bounds on the unique root and its departure from independence.
We never assert that rounded parameter vectors have equal laws.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact import Model, compare, error_law, interior, require

D, G, A, ALPHA = F(43, 49), F(6, 7), F(144, 245), F(480, 7)
P0, B0 = F(7, 706), F(59771, 69188)
SCALES = (2, 4, 8, 12, 20)
STEPS = 96


@dataclass(frozen=True)
class Point:
    p: F
    B: F
    g: F
    h: F
    k: F
    s: F
    residual: F

    @property
    def departure(self) -> F:
        return gap(self.p, self.h * self.s * self.k)


def gap(p: F, w: F) -> F:
    return 98 * p / (3500 * p + 243 * w)


def at(p: F, B: F) -> Point:
    require(0 < p <= F(1, 100) and F(4, 5) <= B <= F(9, 10), "outside rectangle")
    g = (1-B) / D
    J, T = 1-G*g, D+G*B+p
    N = A*J + F(9, 10)*T
    h, k = T/N, A*(1+g*p)/N
    X, Z = 1+F(198, 49)*h, (18*h-13)/7
    s = (B-ALPHA*p) / (k*X-B)
    residual = p + D - B - s*k*Z/(1+s)
    require(k == B*(1-F(9, 10)*h) + A*g*h, "final moment")
    require(k*J == (1+g*p)*(1-F(9, 10)*h), "active moment")
    require(F(1, 7) < s < 5 and F(4, 5) < h < F(17, 20), "root bounds")
    return Point(p, B, g, h, k, s, residual)


def witness() -> None:
    """Match the rational point to the count proof, reversing raw reading 2."""
    t = at(P0, B0)
    require(t.residual == 0 and t.departure == F(4753, 295570), "rational anchor")
    a = F(3, 10) / (1+7*t.p)
    b = F(3, 10) / (1+F(3, 10)*t.h*t.s)
    c = F(3, 10)*t.h*t.s*b

    def make(rates: tuple[F, F, F], g: F, h: F, d: F, e: F, lam: F) -> Model:
        return Model(rates, (1-g, 1-h), (d/(a+d), e/(c+e)), error_law(-(a+d), c+e, lam))

    x = make((F(1, 7), F(6, 7), F(7, 10)), t.g, t.h, 7*t.p*a, b, F(1))
    y = make((F(1, 3), F(20, 21), F(1, 2)), F(9, 7)*t.g, F(27, 25)*t.h,
             F(49, 3)*t.p*a, F(5, 9)*b, 1-t.departure)
    require((x, y) == interior(), "anchor disagrees with the count proof")
    first, _ = compare(x, y)
    require(min(first.probabilities()) > F(1, 50_000), "cell margin")


@dataclass(frozen=True)
class Bracket:
    low: Point
    high: Point
    d_low: F
    d_high: F


def bracket(p: F) -> Bracket:
    """Bisect on B. The secant proof implies h and k decrease and s increases."""
    lo, hi = at(p, F(4, 5)), at(p, F(9, 10))
    require(lo.residual > 0 > hi.residual, "initial signs")
    for _ in range(STEPS):
        m = at(p, (lo.B+hi.B)/2)
        if m.residual == 0:
            lo = hi = m
            break
        if m.residual > 0:
            lo = m
        else:
            hi = m
    require(lo.residual >= 0 >= hi.residual, "final signs")
    require(0 <= hi.B-lo.B <= F(1, 10*2**STEPS), "root width")
    require(hi.h <= lo.h and hi.k <= lo.k and lo.s <= hi.s, "endpoint order")
    # Bound each positive factor separately. The product itself need not be monotone.
    d_low = gap(p, lo.h*hi.s*lo.k)
    d_high = gap(p, hi.h*lo.s*hi.k)
    require(p/4 < d_low <= d_high < 13*p, "linear comparison")
    require(d_high-d_low < p/F(10**24), "departure width")
    return Bracket(lo, hi, d_low, d_high)


def short(x: F, y: F) -> str:
    def fmt(v: F) -> str:
        with localcontext() as ctx:
            ctx.prec = 80
            return f"{Decimal(v.numerator)/Decimal(v.denominator):.8E}"
    require(fmt(x) == fmt(y), "display precision")
    return fmt(x)


def main() -> None:
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--bounds", action="store_true", help="Print exact rational endpoints")
    args.add_argument("--p", type=F, help="One rational scale in (0, 1/100]")
    opt = args.parse_args()
    witness()
    print("Exact anchor and 32 positive labelled cells agree.")
    print("p   B   1-lambda'   u2   u2'   (rounded)")
    scales = (opt.p,) if opt.p is not None else tuple(F(1, 10**n) for n in SCALES)
    for p in scales:
        t = bracket(p)
        ua, ub = p/(p+F(1, 7)), p/(p+F(3, 49))
        print(short(p, p), short(t.low.B, t.high.B), short(t.d_low, t.d_high),
              short(ua, ua), short(ub, ub))
        if opt.bounds:
            print("  B in", t.low.B, t.high.B)
            print("  1-lambda' in", t.d_low, t.d_high)


if __name__ == "__main__":
    main()
