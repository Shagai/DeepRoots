"""Small rational polynomial and sign tools for the candidate equations."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q

Interval = tuple[Q, Q]


@dataclass(frozen=True)
class Poly:
    """Ascending rational coefficients, with the zero polynomial stored as ()."""

    c: tuple[Q, ...] = ()

    def __post_init__(self) -> None:
        end = len(self.c)
        while end and not self.c[end - 1]:
            end -= 1
        object.__setattr__(self, "c", tuple(Q(k) for k in self.c[:end]))

    @property
    def degree(self) -> int:
        return len(self.c) - 1

    def __call__(self, x: Q) -> Q:
        value = Q(0)
        for a in reversed(self.c):
            value = x * value + a
        return value

    def __neg__(self) -> Poly:
        return Poly(tuple(-a for a in self.c))

    def __add__(self, other: Poly) -> Poly:
        n = max(len(self.c), len(other.c))
        a = self.c + (Q(0),) * (n - len(self.c))
        b = other.c + (Q(0),) * (n - len(other.c))
        return Poly(tuple(x + y for x, y in zip(a, b, strict=True)))

    def __sub__(self, other: Poly) -> Poly:
        return self + (-other)

    def __mul__(self, other: Q | int | Poly) -> Poly:
        if not isinstance(other, Poly):
            return Poly(tuple(a * other for a in self.c))
        out = [Q(0)] * (self.degree + other.degree + 1)
        for i, a in enumerate(self.c):
            for j, b in enumerate(other.c):
                out[i + j] += a * b
        return Poly(tuple(out))

    def divide(self, divisor: Poly) -> tuple[Poly, Poly]:
        if not divisor.c:
            raise ZeroDivisionError("polynomial")
        rem = self
        coeff = [Q(0)] * (self.degree - divisor.degree + 1)
        while rem.degree >= divisor.degree:
            shift = rem.degree - divisor.degree
            factor = rem.c[-1] / divisor.c[-1]
            coeff[shift] = factor
            rem = rem - Poly((Q(0),) * shift + divisor.c) * factor
        return Poly(tuple(coeff)), rem

    def derivative(self) -> Poly:
        return Poly(tuple(i * v for i, v in enumerate(self.c) if i))

    def gcd(self, other: Poly) -> Poly:
        a, b = self, other
        while b.c:
            a, b = b, a.divide(b)[1]
        return a * (1 / a.c[-1]) if a.c else a

    def squarefree(self) -> Poly:
        if not self.c:
            raise ValueError("zero polynomial has no finite root list")
        return self.divide(self.gcd(self.derivative()))[0]

    def chain(self, test: Poly) -> tuple[Poly, ...]:
        """Signed remainders starting at P and P' test modulo P."""
        a, b = self, (self.derivative() * test).divide(self)[1]
        out = [a]
        while b.c:
            out.append(b)
            a, b = b, -a.divide(b)[1]
        return tuple(out)

    def isolators(self) -> list[Interval]:
        """One disjoint open rational interval per distinct real root."""
        f = self.squarefree()
        if not f.degree:
            return []
        bound = 1 + sum((abs(a / f.c[-1]) for a in f.c[:-1]), Q(0))
        chain = f.chain(Poly((Q(1),)))
        todo = [(-bound, bound)]
        answer: list[Interval] = []
        while todo:
            low, high = todo.pop()
            count = query(chain, (low, high))
            if count == 1:
                answer.append((low, high))
            if count > 1:
                # At most deg(f) attempted interior points can be roots.
                for k in range(2, 3 + f.degree):
                    mid = low + (high - low) / k
                    if f(mid):
                        todo.extend(((mid, high), (low, mid)))
                        break
                else:
                    raise ArithmeticError("isolator subdivision")
        return answer


def query(chain: tuple[Poly, ...], interval: Interval) -> int:
    """Sum of the signs of the test at square-free roots inside the interval."""
    def variations(x: Q) -> int:
        values = [p(x) for p in chain]
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    lo, hi = interval
    if not lo < hi or not chain[0](lo) or not chain[0](hi):
        raise ValueError("open root interval requires nonroot endpoints")
    return variations(lo) - variations(hi)
