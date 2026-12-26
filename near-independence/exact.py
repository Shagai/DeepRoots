"""Exact finite comparisons for the shared-source model. No sampling or fitting."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import lcm, prod

# Index bits from low to high give R, F2, F3, Y2, Y3. A set bit denotes +1.
LABELS = tuple(tuple(1 if i & (1 << j) else -1 for j in range(5)) for i in range(32))
ERROR_SIGNS = ((1, 1), (1, -1), (-1, 1), (-1, -1))


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


@dataclass(frozen=True)
class Model:
    switches: tuple[F, F, F]
    copies: tuple[F, F]
    early: tuple[F, F]
    errors: tuple[F, ...]  # joint error probabilities in ERROR_SIGNS order

    @property
    def rates(self) -> tuple[F, ...]:
        return self.switches + self.copies + self.early

    @property
    def gains(self) -> tuple[F, F]:
        a, b, c, d = self.errors
        return a + b - c - d, a - b + c - d

    @property
    def multiplier(self) -> F:
        a, b, c, d = self.errors
        return (a - b - c + d) / prod(self.gains)

    @property
    def independent(self) -> bool:
        a, b, c, d = self.errors
        return a * d == b * c

    @property
    def weights(self) -> tuple[int, ...]:
        scale = lcm(*(p.denominator for p in self.errors))
        return tuple(p.numerator * (scale // p.denominator) for p in self.errors)

    def validate(self) -> None:
        require((len(self.switches), len(self.copies), len(self.early), len(self.errors))
                == (3, 2, 2, 4), "model dimensions")
        require(all(isinstance(p, F) for p in self.rates + self.errors), "rational inputs")
        require(all(0 < p < 1 for p in self.rates), "strict switch, copy and timing bounds")
        require(min(self.errors) > 0 and sum(self.errors) == 1, "joint error law")
        require(all(0 < abs(q) < 1 for q in self.gains), "nonzero error means")


def error_law(q2: F, q3: F, multiplier: F) -> tuple[F, ...]:
    """Use the signed means of the two raw errors, before reorientation."""
    return tuple((1 + i*q2 + j*q3 + i*j*multiplier*q2*q3) / 4 for i, j in ERROR_SIGNS)


@dataclass(frozen=True)
class Counts:
    total: int
    cells: tuple[int, ...]

    def probabilities(self) -> tuple[F, ...]:
        return tuple(F(n, self.total) for n in self.cells)


def enumerate_counts(model: Model) -> Counts:
    """Push five fair signs, seven flags and one error pair through the model."""
    # Each flag has a number of tickets for failure and for success.
    model.validate()
    tickets = [(p.denominator - p.numerator, p.numerator) for p in model.rates]
    errors = tuple(zip(ERROR_SIGNS, model.weights, strict=True))
    counts = dict.fromkeys(LABELS, 0)
    for flags in product((0, 1), repeat=7):
        weight = prod(t[f] for t, f in zip(tickets, flags, strict=True))
        switch1, switch2, switch3, copy2, copy3, early2, early3 = flags
        for source, outside, base1, base2, base3 in product((-1, 1), repeat=5):
            ref = source if switch1 else base1
            pre2 = source if switch2 else base2
            pre3 = source if switch3 else base3
            # Both copies target the realized reference, including its baseline.
            f2 = ref if copy2 else pre2
            f3 = ref if copy3 else pre3
            # An inactive site reuses its baseline. A late reading follows the copy.
            read2 = (outside if switch2 else base2) if early2 else f2
            read3 = (outside if switch3 else base3) if early3 else f3
            for (i, j), n in errors:
                counts[ref, f2, f3, i*read2, j*read3] += weight * n

    total = 32 * prod(p.denominator for p in model.rates) * sum(model.weights)
    cells = tuple(counts[label] for label in LABELS)
    require(len(counts) == 32 and min(cells) > 0 and sum(cells) == total, "cell masses")
    require(cells == cells[::-1], "simultaneous sign reversal")
    return Counts(total, cells)


def conditional_law(model: Model) -> tuple[F, ...]:
    """A second calculation for the same law, conditioning on z = R times source.

    Align each sign with the realized reference. At site i, P is twice the
    conditional mass of an aligned final h. L + K times the aligned outsider
    sign is the corresponding reading-weighted mass on this scale.
    """
    def terms(i: int, h: int, z: int) -> tuple[F, F, F]:
        r, t, u = model.switches[i+1], model.copies[i], model.early[i]
        q = model.gains[i]
        p = 1 + h*(t + (1-t)*r*z)
        late_and_baseline = q*h*((1-u)*p + u*(1-r)*(1-t))
        shared = q*u*r*(1 + h*(t + (1-t)*z))
        return p, late_and_baseline, shared

    result = []
    for ref, f2, f3, y2, y3 in LABELS:
        mass = F(0)
        for z in (-1, 1):
            p2, l2, k2 = terms(0, ref*f2, z)
            p3, l3, k3 = terms(1, ref*f3, z)
            # The two early readings share a fair sign whose square is one.
            row = (p2*p3 + ref*y2*l2*p3 + ref*y3*l3*p2
                   + y2*y3*model.multiplier*(l2*l3 + k2*k3))
            mass += (1 + z*model.switches[0])*row/64
        result.append(mass)
    return tuple(result)


def compare(a: Model, b: Model) -> tuple[Counts, Counts]:
    """Check each physical rate, both error tables and every labelled probability."""
    a.validate()
    b.validate()
    require(b.switches[0] - a.switches[0] == F(4, 21), "reference gap")
    require(all(x != y for x, y in zip(a.rates[:5], b.rates[:5], strict=True)),
            "all five physical rates must change")
    require(a.independent and not b.independent, "error independence")
    require(a.multiplier == 1 and 0 < b.multiplier < 1, "multipliers")
    first, second = enumerate_counts(a), enumerate_counts(b)
    require(first.probabilities() == second.probabilities(), "unequal labelled laws")
    require(conditional_law(a) == first.probabilities() == conditional_law(b),
            "enumeration and conditional laws disagree")
    return first, second


def interior() -> tuple[Model, Model]:
    """The one strict witness. Site 2 has a negative raw error mean here."""
    a = Model((F(1, 7), F(6, 7), F(7, 10)), (F(1193, 1412), F(49, 279)),
              (F(49, 755), F(291, 322)), error_law(-F(3, 10), F(3, 10), F(1)))
    b = Model((F(1, 3), F(20, 21), F(1, 2)), (F(7913, 9884), F(17, 155)),
              (F(343, 2461), F(485, 578)),
              error_law(-F(2461, 7550), F(289, 1610), F(290817, 295570)))
    require(a.gains == (-F(3, 10), F(3, 10)) and b.gains == (-F(2461, 7550), F(289, 1610)),
            "interior signed gains")
    require(b.multiplier == F(290817, 295570), "interior multiplier")
    require(a.weights == (91, 49, 169, 91), "first error weights")
    require(b.weights == (2859772202707, 1983609247893, 5615667990293, 3912155099107),
            "second error weights")
    return a, b
