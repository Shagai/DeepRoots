"""Appendix A. Exact certificates for genericity and the strict witness, using Python 3.11+.

Run python3 -IB inverse.py. No numerical root finder or sampled observations.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact import LABELS, Model, enumerate_counts, error_law, interior, require


@dataclass(frozen=True)
class Law:
    B: tuple[F, F]
    C: F
    c: tuple[F, F]
    a: tuple[F, F]
    U: tuple[F, ...]
    D: tuple[F, ...]
    epsilon: int


def observe(cells: tuple[F, ...]) -> Law:
    """Derive all inputs from labelled probabilities, orienting both readings."""
    def moment(*indices: int) -> F:
        return sum((p * prod(label[i] for i in indices)
                    for label, p in zip(LABELS, cells, strict=True)), F(0))

    def sign(x: F) -> int:
        require(x != 0, "zero orientation or multiplier")
        return 1 if x > 0 else -1

    B2, B3, k = moment(0, 1), moment(0, 2), moment(1, 2)
    raw2, raw3 = moment(1, 3), moment(2, 4)
    s, t = sign(raw2), sign(raw3)
    A2, A3 = abs(raw2), abs(raw3)
    c2, c3 = s*moment(0, 3)/B2, t*moment(0, 4)/B3
    require(0 < c2 < A2 and 0 < c3 < A3 and k > B2*B3, "strict pair constraints")
    U = c2*c3*k, A2*c3*B3, A3*c2*B2, A2*A3
    D = tuple(s*t*moment(3, 4, *extra) for extra in ((), (0, 1), (0, 2), (1, 2)))
    return Law((B2, B3), k-B2*B3, (c2, c3), (A2-c2, A3-c3), U, D, sign(D[3]))


class Trial:
    """Evaluate the polynomials even where h is physically inadmissible."""

    def __init__(self, law: Law, h: F) -> None:
        self.law, self.h = law, h
        B2, B3 = law.B
        self.W = tuple(h*law.epsilon*d-u for d, u in zip(law.D, law.U, strict=True))
        M, e2, e3, e23 = self.W
        self.p = p = M-e2-e3+e23
        l2, l3 = M-e2, M-e3
        self.l = l2, l3
        self.f = e2-B2*M, e3-B3*M
        self.n = p-2*(1-B2)*l3, p-2*(1-B3)*l2
        self.H = M*p-2*l2*l3
        self.L = M*p-l2*l3
        self.P = law.C*self.H**2 - self.L*prod(self.n)
        self.S = p**2*prod(self.f) - prod(law.a)*M*prod(self.n)

    def recover(self) -> Model:
        law, h, M, p, H = self.law, self.h, self.W[0], self.p, self.H
        require(self.P == self.S == 0, "common root")
        require(min(h, M, p, H, *self.f, *self.n) > 0 and 2*min(self.l) > p,
                "strict root constraints")
        l2, l3 = self.l
        x, g2, g3 = H/(M*p), p/(2*l3), p/(2*l2)
        r2, r3 = (M*n/H for n in self.n)
        d2, d3 = (a*H/(p*f) for a, f in zip(law.a, self.f, strict=True))
        q2, q3 = law.c[0]+d2, law.c[1]+d3
        require(0 < q2 < 1 and 0 < q3 < 1, "gain bounds")
        model = Model((x, r2, r3), (1-g2, 1-g3), (d2/q2, d3/q3),
                      error_law(q2, q3, law.epsilon/h))
        model.validate()  # Includes the four strict error masses.

        b2, b3 = (1-B for B in law.B)
        v2, v3 = 2*b2*l3/p, 2*b3*l2/p
        tau, z, gamma = 2*prod(law.a)/p, 2*b2*b3*M/p, law.C/(b2*b3)
        T = gamma*(z-v2*v3) - (1-v2)*(1-v3)
        require(T == x*r2*r3 and (tau-1)*T == z-1, "cubic constraint")
        return model


def genericity() -> None:
    """Verify the displayed congruences and the coprimality argument."""
    q = F(1, 3)
    point = Model((F(1, 2), q, 2*q), (F(1, 5), F(1, 4)), (q, F(1, 2)),
                  error_law(q, q, F(1, 2)))
    law = observe(enumerate_counts(point).probabilities())
    require(min(point.errors) == F(7, 72) and law.B == (q, F(1, 2))
            and law.C == F(1, 10) and prod(law.a) == F(1, 405), "certificate inputs")
    require(Trial(law, F(2)).recover() == point, "known root")
    negative = replace(point, errors=error_law(q, q, F(-1, 2)))
    other = observe(enumerate_counts(negative).probabilities())
    require(Trial(other, F(2)).recover() == negative, "negative multiplier")

    def residue(x: F) -> int:
        return x.numerator * pow(x.denominator, -1, 7) % 7

    # Five distinct field values determine each polynomial of degree at most four.
    for h in range(5):
        w = Trial(law, F(h))
        actual = w.W + w.n + (w.H, w.L, w.P, w.S)
        cubic = 5*h**3 + 5*h**2 + 4*h + 2
        quad = 3*h**2 + 5*h + 3
        expected = (3*h+4, 6, 1, h+1, 1, h, h**2-3*h+4, 3*h**2+5,
                    (h-2)*cubic, (h-2)*h*quad)
        require(tuple(map(residue, actual)) == tuple(y % 7 for y in expected),
                f"congruences at h={h}")
        require((cubic-(4*h+2)*quad) % 7 == (3*h+3) % 7, "linear remainder")
        if h == 0:
            require(cubic % 7 != 0, "constant term")
    disc = (5**2-4*3*3) % 7
    require(disc == 3 and disc not in {i*i % 7 for i in range(7)}, "irreducibility")
    print("Coprime cubics modulo 7 verified. Both signs pass known-root recovery.")


def candidates(law: Law) -> tuple[F, F]:
    """Eliminate the cubic terms for the strict witness, without assuming its roots."""
    h0 = law.U[0]/(law.epsilon*law.D[0])
    bad = Trial(law, h0)
    require(h0 > 0 and bad.W[0] == bad.P == bad.S == 0, "common linear factor M")
    print(f"Discard h={h0} because M=0.")

    # M is affine with nonzero slope. P/M and S/M have degree at most three.
    # Their third differences are six times their leading cubic coefficients.
    rows = [Trial(law, F(i)) for i in range(4)]
    left = [w.P/w.W[0] for w in rows]
    right = [w.S/w.W[0] for w in rows]

    def third(y: list[F]) -> F:
        return y[3]-3*y[2]+3*y[1]-y[0]

    u, v = third(left), third(right)
    y = [v*p-u*s for p, s in zip(left, right, strict=True)]
    a = (y[2]-2*y[1]+y[0])/2
    b, c = y[1]-y[0]-a, y[0]
    require(third(y) == 0 and a != 0, "quadratic elimination")
    disc = b*b-4*a*c
    require(disc > 0, "distinct real roots")
    root = F(isqrt(disc.numerator), isqrt(disc.denominator))
    require(root**2 == disc, "rational square root")
    lo, hi = sorted(((-b-root)/(2*a), (-b+root)/(2*a)))
    return lo, hi


def witness() -> None:
    raw = interior()
    cells = enumerate_counts(raw[0]).probabilities()
    law = observe(cells)
    for h, expected in zip(candidates(law), raw, strict=True):
        model = Trial(law, h).recover()
        # Return the first error coordinate to the raw convention (++,+-,-+,--).
        e = model.errors
        original = replace(model, errors=e[2:]+e[:2])
        require(original == expected, "full parameter vector")
        require(enumerate_counts(original).probabilities() == cells, "32 raw cells")
        print(f"h={h}  lambda={model.multiplier}  kappa={model.multiplier*prod(model.gains)}")
        print("  switches", *model.switches, " copies", *model.copies)
        print("  timings", *model.early, " gains", *model.gains)
    print("Exactly two admissible roots. Both match all 32 labelled probabilities.")


if __name__ == "__main__":
    genericity()
    witness()
