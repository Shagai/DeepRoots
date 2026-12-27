"""Decide membership of rational x in the exact unrestricted reference set.

After eliminating w3, use one open rational interval and weak one-sided
constraints. Sign queries at their roots include ties, so tables with a
zero timing atom are handled without tolerances or a numerical grid.
"""
from __future__ import annotations

from fractions import Fraction as Q
from itertools import product
from typing import Iterator

from .inverse import Local, Observed, SIGNS
from .algebra import Poly, query

ONE = Poly((Q(1),))
W = Poly((Q(0), Q(1)))


def _strict(site: Local, n: Poly, m: Poly) -> Iterator[Poly]:
    """Linear polynomials strictly positive after substituting s=n/m>0."""
    _, c, e, a, b, T, V = site
    yield n * (1 - c) - m * a
    yield n * (1 - e) - m * b
    for i, j in product(SIGNS, repeat=2):
        yield n * (1 + i * c + j * e + i * j * T) + m * (i * a + j * b + i * j * V)


def _weak(site: Local, n: Poly, m: Poly) -> Iterator[Poly]:
    """Timing table cuts, all nonnegative. The gain tests have guaranteed s>0."""
    a, b = site.c1 / site.a1, site.c2 / site.a2
    if not site.T:
        if site.V:
            gap = n * n * (a * b) - m * m
            yield gap
            yield -gap
        return
    y = site.V / site.T
    if y < 0:
        raise ValueError("opposite signs")
    yield m * m * y + m * n * (2 * min(a, b) * y) + n * n * (a * b * y - abs(a - b))
    yield m * m * y + m * n * 2 + n * n * (a + b - y * a * b)
    yield (n * n * m * (a + b + a * b * y)
           + n * n * n * (2 * a * b) - m * m * m * y)


def _intersect(lo: Q, hi: Q, cuts: list[Poly]) -> bool:
    """Each weak cut has a constant sign or one crossing in this open interval."""
    lower: list[Poly] = []
    upper: list[Poly] = []
    for p in cuts:
        left, right = p(lo), p(hi)
        if min(left, right) >= 0:
            continue
        if max(left, right) <= 0:
            return False
        if left < 0:
            lower.append(p)
        else:
            upper.append(p)
    # Every active lower endpoint must be inside every upper cut. The
    # endpoints of the outer open interval cannot be crossing roots.
    for p in lower:
        f = p.squarefree()
        for q in upper:
            if query(f.chain(q), (lo, hi)) < 0:
                return False
    return True


def attainable(obs: Observed, x: Q) -> bool:
    """Exact membership with arbitrary within-pair association, including zero product."""
    if not isinstance(x, Q):
        raise TypeError("use exact Fraction input")
    if not 0 < x < 1:
        return False
    A, B, C = obs.left.B, obs.right.B, obs.C
    z = C * (1 - x) / (1 + x)  # w2*w3
    lo = max(z / (1 - B), (C - z) / (2 * B))
    hi = min(1 - A, 2 * A * z / (C - z))
    # Variable W is w2. Site 3 has w3=z/W, so its denominator is positive.
    cuts: list[Poly] = []
    for site, n, m in [(obs.left, ONE * (1 - A) - W, ONE),
                       (obs.right, W * (1 - B) - ONE * z, W)]:
        for p in _strict(site, n, m):
            if p.degree < 1:
                if p(Q(0)) <= 0:
                    return False
            else:
                a, b = p.c
                if b > 0:
                    lo = max(lo, -a / b)
                else:
                    hi = min(hi, -a / b)
        if lo >= hi:
            return False
        cuts.extend(_weak(site, n, m))
    return _intersect(lo, hi, cuts)


def bracket(obs: Observed, witness: Q, bits: int = 32) -> tuple[Q, Q, Q, Q]:
    """Enclose each endpoint within 2^-bits. No assertion of endpoint inclusion.

    The witness must be attainable. The projection is an interval, so each
    search moves its inner endpoint only upon a positive membership check.
    """
    if type(bits) is not int or not 1 <= bits <= 256:
        raise ValueError("bits must be in 1..256")
    if not attainable(obs, witness):
        raise ValueError("need a feasible rational witness")
    lo, a, b, hi = Q(), witness, witness, Q(1)
    for _ in range(bits):
        mid = (lo + a) / 2
        if attainable(obs, mid):
            a = mid
        else:
            lo = mid
        mid = (b + hi) / 2
        if attainable(obs, mid):
            b = mid
        else:
            hi = mid
    return lo, a, b, hi
