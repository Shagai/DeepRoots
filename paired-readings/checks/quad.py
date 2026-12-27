"""Exact real quadratic arithmetic for the boundary calculations.

All operations at a candidate use one quadratic field. Comparisons work across
different fields by sign tests and squaring. There is no root tolerance.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import total_ordering
from math import isqrt

ZERO = Q(0)


def sign(x: Q) -> int:
    return (x > 0) - (x < 0)


def polarity(a: Q, b: Q, d: Q) -> int:
    """Sign of a + b sqrt(d) for d >= 0."""
    if not (b and d):
        return sign(a)
    if a * b >= 0:
        return sign(b)
    return sign(a) * sign(a * a - b * b * d)


@total_ordering
@dataclass(frozen=True, eq=False)
class Root:
    """a + b sqrt(d), with a rational stored as b = d = 0."""

    a: Q
    b: Q = ZERO
    d: Q = ZERO

    def __post_init__(self) -> None:
        if not all(isinstance(v, Q) for v in (self.a, self.b, self.d)) or self.d < 0:
            raise ValueError("expected rational coefficients and real square root")
        if self.d or self.b:
            s = Q(isqrt(self.d.numerator), isqrt(self.d.denominator))
            if not self.b or s * s == self.d:
                object.__setattr__(self, "a", self.a + self.b * s)
                object.__setattr__(self, "b", ZERO)
                object.__setattr__(self, "d", ZERO)

    def rational(self) -> Q:
        if self.b:
            raise ValueError("irrational witness")
        return self.a

    def __str__(self) -> str:
        if not self.b:
            return str(self.a)
        return f"({self.a})+({self.b})*sqrt({self.d})"

    def _field(self, other: Root) -> Q:
        if self.d and other.d and self.d != other.d:
            raise ValueError("different fields in arithmetic")
        return self.d or other.d

    def __add__(self, other: Number) -> Root:
        z = root(other)
        return Root(self.a + z.a, self.b + z.b, self._field(z))

    __radd__ = __add__

    def __neg__(self) -> Root:
        return Root(-self.a, -self.b, self.d)

    def __sub__(self, other: Number) -> Root:
        return self + (-other)

    def __rsub__(self, other: Number) -> Root:
        return (-self) + other

    def __mul__(self, other: Number) -> Root:
        z = root(other)
        d = self._field(z)
        return Root(self.a * z.a + self.b * z.b * d, self.a * z.b + self.b * z.a, d)

    __rmul__ = __mul__

    def inverse(self) -> Root:
        norm = self.a * self.a - self.d * self.b * self.b
        return Root(self.a / norm, -self.b / norm, self.d)

    def __truediv__(self, other: Number) -> Root:
        return self * root(other).inverse()

    def __rtruediv__(self, other: Number) -> Root:
        return self.inverse() * other

    def _compare(self, z: Root) -> int:
        # Compare a-z.a + b sqrt(d) to z.b sqrt(z.d).
        h = self.a - z.a
        left, right = polarity(h, self.b, self.d), sign(z.b)
        if left != right:
            return sign(Q(left - right))
        square = h * h + self.b * self.b * self.d - z.b * z.b * z.d
        return left * polarity(square, 2 * h * self.b, self.d)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, (Root, int, Q)) and self._compare(root(other)) == 0

    def __lt__(self, other: Number) -> bool:
        return self._compare(root(other)) < 0


Number = Root | Q | int


def root(x: Number) -> Root:
    if isinstance(x, Root):
        return x
    if not isinstance(x, (int, Q)):
        raise TypeError("expected exact input")
    return Root(Q(x))


def roots(a: Q, b: Q, c: Q) -> tuple[Root, ...]:
    """Isolated real roots of a quadratic, linear or constant polynomial."""
    if not a:
        return (Root(-c / b),) if b else ()
    disc = b * b - 4 * a * c
    if disc < 0:
        return ()
    center = -b / (2 * a)
    if not disc:
        return (Root(center),)
    return (Root(center, Q(-1) / (2 * a), disc), Root(center, Q(1) / (2 * a), disc))
