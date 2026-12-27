"""Exact paired-panel inverse. Inputs are three labelled population laws, never fitted data.

Use read_panels on complete rational tables, then candidates for named or
disjunctive calibrations. A candidate returns the two local retentions
and the channel parameters, even for roots from distinct quadratic fields.
See the accompanying paper and the guide to the projection.
"""
from __future__ import annotations

from fractions import Fraction as Q
from itertools import product
from math import prod
from typing import Literal, NamedTuple

from .quad import Root, root

Cell = tuple[int, ...]
Table = dict[Cell, Q]
Panels = dict[str, Table]
SIGNS = (-1, 1)
Assumption = Literal["errors", "timing", "either"]


class Local(NamedTuple):
    B: Q
    c1: Q
    c2: Q
    a1: Q
    a2: Q
    T: Q
    V: Q

    @property
    def H(self) -> Q:
        return self.c1 * self.a2 + self.c2 * self.a1

    @property
    def psi(self) -> Q:
        return self.V / self.H


class Observed(NamedTuple):
    left: Local
    right: Local
    C: Q


class Solution(NamedTuple):
    s: Root
    u: Root
    v: Root
    early_joint: Root
    q: Root
    r: Root
    kappa: Root

    def channel(self) -> tuple[Q, ...]:
        """Return the direct enumerator's input when all entries are rational."""
        return tuple(z.rational() for z in self[1:])


class Pair(NamedTuple):
    left: Solution
    right: Solution

    def physical(self, obs: Observed) -> tuple[Q, ...]:
        """Recover the five physical rates for a rational solution."""
        s, t = self.left.s.rational(), self.right.s.rational()
        u, v = 1 - obs.left.B - s, 1 - obs.right.B - t
        x = (obs.C - u * v) / (obs.C + u * v)
        g, h = s + u / (1 - x), t + v / (1 - x)
        return x, 1 - s / g, 1 - t / h, 1 - g, 1 - h

    def compare_reference(self, obs: Observed, x: Q) -> int:
        """Sign of the reference rate minus rational x, also for unrelated radicals."""
        if x <= 0:
            return 1
        if x >= 1:
            return -1
        u, v = 1 - obs.left.B - self.left.s, 1 - obs.right.B - self.right.s
        test = obs.C * (1 - x) / (1 + x) / v
        return int(u < test) - int(u > test)


def _moment(panel: Table, *indices: int) -> Q:
    return sum((p * prod(z[j] for j in indices) for z, p in panel.items()), Q())


def read_panels(data: Panels) -> Observed:
    """Reject wrong labels, nonpositive masses, inconsistent overlaps and odd moments."""
    if set(data) != {"final", "site2", "site3"}:
        raise ValueError("expected exactly three panels")
    for name, table in data.items():
        n = 3 if name == "final" else 4
        if (set(table) != set(product(SIGNS, repeat=n))
                or any(type(z) is not int for cell in table for z in cell)):
            raise ValueError("wrong sign labels")
        if any(type(p) is not Q for p in table.values()):
            raise TypeError("use Fraction for every probability")
        if min(table.values()) <= 0 or sum(table.values()) != 1:
            raise ValueError("invalid probability table")
        if any(table[tuple(-v for v in cell)] != p for cell, p in table.items()):
            raise ValueError("sign reversal fails")

    def site(index: int) -> Local:
        table = data[f"site{index}"]
        B = _moment(table, 0, 1)
        if not 0 < B < 1 or B != _moment(data["final"], 0, index - 1):
            raise ValueError("invalid or inconsistent final contrast")
        c1, c2 = (_moment(table, 0, j) / B for j in (2, 3))
        a1, a2 = _moment(table, 1, 2) - c1, _moment(table, 1, 3) - c2
        T = _moment(table, 0, 1, 2, 3) / B
        V = _moment(table, 2, 3) - T
        if min(c1, c2, a1, a2) <= 0 or max(c1 + a1, c2 + a2) >= 1 or T * V < 0:
            raise ValueError("invalid local moments")
        return Local(B, c1, c2, a1, a2, T, V)

    left, right = site(2), site(3)
    C = _moment(data["final"], 1, 2) - left.B * right.B
    if C <= 0:
        raise ValueError("nonpositive covariance")
    return Observed(left, right, C)


def calibrated(site: Local, multiplier: Q) -> Solution | None:
    """Find the only possible local vector for a specified nonzero signed multiplier."""
    if not isinstance(multiplier, Q):
        raise TypeError("use an exact Fraction multiplier")
    if not multiplier:
        raise ValueError("zero calibration requires the unrestricted set")
    B, c1, c2, a1, a2, T, V = site
    D, E, K = T / multiplier - c1 * c2, V / multiplier - site.H, a1 * a2
    disc = E * E + 4 * D * K
    if disc < 0:
        return None
    denom = Root(E, Q(1), disc)
    if denom <= 0:
        return None
    s = 2 * K / denom
    if not 0 < s < 1 - B:
        return None
    q, r, kappa = c1 + a1 / s, c2 + a2 / s, T + V / s
    if (not 0 < q < 1 or not 0 < r < 1 or kappa != multiplier * q * r
            or any(1 + i * q + j * r + i * j * kappa <= 0
                   for i, j in product(SIGNS, repeat=2))):
        return None
    u, v = a1 / (s * q), a2 / (s * r)
    both = (u + v - V / (s * kappa)) / 2
    if min(both, u - both, v - both, 1 - u - v + both) < 0:
        return None
    return Solution(s, u, v, both, q, r, kappa)


def _choices(site: Local, assumption: Assumption) -> list[Solution]:
    if assumption not in ("errors", "timing", "either"):
        raise ValueError("unknown calibration assumption")
    values = set()
    if assumption != "timing":
        values.add(Q(1))
    if assumption != "errors" and site.psi:
        values.add(site.psi)
    return [sol for value in sorted(values) if (sol := calibrated(site, value)) is not None]


def physical_test(obs: Observed, left: Root, right: Root) -> bool:
    """Use only same-field arithmetic and exact cross-field comparisons."""
    u, v = 1 - obs.left.B - left, 1 - obs.right.B - right
    return (u > 0 and v > 0 and u < obs.C / v and 2 * obs.left.B + u > obs.C / v
            and 2 * obs.right.B + v > obs.C / u and min(left, right) > root(0))


def candidates(obs: Observed, site2: Assumption, site3: Assumption) -> list[Pair]:
    """Nonzero-product model. 'either' is a separate disjunction at each site."""
    return [Pair(left, right)
            for left, right in product(_choices(obs.left, site2), _choices(obs.right, site3))
            if physical_test(obs, left.s, right.s)]
