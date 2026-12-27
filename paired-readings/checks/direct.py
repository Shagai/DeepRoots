"""Exact marginal tables from fair signs, switches, copies and readings."""

from fractions import Fraction
from itertools import product
from math import prod

Vector = tuple[int | Fraction, ...] | list[int | Fraction]
Cell = tuple[int, ...]
Table = dict[Cell, Fraction]
Signs = (-1, 1)


def _vector(values: Vector, size: int, label: str) -> tuple[Fraction, ...]:
    if not isinstance(values, (tuple, list)):
        raise TypeError(f"{label} must be a tuple or list")
    if len(values) != size:
        raise ValueError(f"{label} needs {size} entries")
    if any(type(v) not in (int, Fraction) for v in values):
        raise TypeError(f"{label} needs exact int or Fraction entries")
    return tuple(Fraction(v) for v in values)


def _strict(values: tuple[Fraction, ...], label: str) -> None:
    if any(not 0 < v < 1 for v in values):
        raise ValueError(f"{label} must lie strictly between 0 and 1")


def _channel(site: Vector) -> Table:
    """Keys give two early flags then two error signs. Timing atoms may vanish."""
    u, v, both, a, b, k = _vector(site, 6, "site")
    _strict((u, v, a, b), "early probabilities and error means")
    timing = {(1, 1): both, (1, 0): u - both, (0, 1): v - both, (0, 0): 1 - u - v + both}
    if min(timing.values()) < 0:
        raise ValueError("infeasible timing table")
    errors = {(s, t): (1 + s * a + t * b + s * t * k) / 4 for s, t in product(Signs, repeat=2)}
    if min(errors.values()) <= 0:
        raise ValueError("each error atom must be strictly positive")
    return {flags + signs: p * q for flags, p in timing.items() for signs, q in errors.items()}


def _physical(rates: tuple[Fraction, ...], shared: bool) -> tuple[Table, Table, Table]:
    """Count (R,F2,F3), (R,F2,X2), (R,F3,X3) over one common denominator."""
    finals, local2, local3 = (dict.fromkeys(product(Signs, repeat=3), 0) for _ in range(3))
    weights = [(p.denominator - p.numerator, p.numerator) for p in rates]
    for flags in product((0, 1), repeat=5):
        on1, on2, on3, copy2, copy3 = flags
        mass = prod(pair[flag] for pair, flag in zip(weights, flags, strict=True))
        for source, base1, base2, base3, h2 in product(Signs, repeat=5):
            for h3 in ((h2,) if shared else Signs):
                ref = source if on1 else base1
                x2 = h2 if on2 else base2
                x3 = h3 if on3 else base3
                pre2 = source if on2 else base2
                pre3 = source if on3 else base3
                f2 = ref if copy2 else pre2
                f3 = ref if copy3 else pre3
                finals[ref, f2, f3] += mass
                local2[ref, f2, x2] += mass
                local3[ref, f3, x3] += mass
    denominator = (32 if shared else 64) * prod(p.denominator for p in rates)

    def probabilities(counts: dict[Cell, int]) -> Table:
        return {key: Fraction(n, denominator) for key, n in counts.items()}

    return probabilities(finals), probabilities(local2), probabilities(local3)


def _reports(latent: Table, channel: Table) -> Table:
    observed = dict.fromkeys(product(Signs, repeat=4), Fraction(0))
    for (ref, final, early), p in latent.items():
        for (first, second, e1, e2), q in channel.items():
            y1 = e1 * (early if first else final)
            y2 = e2 * (early if second else final)
            observed[ref, final, y1, y2] += p * q
    return observed


def panels(physical: Vector, site2: Vector, site3: Vector, *, shared: bool = False) -> dict[str, Table]:
    """Return three labelled marginal laws. No cross-site report law is needed.

    physical = (x, r2, r3, t2, t3). Each site = (u1, u2, P(both early),
    E[error1], E[error2], E[error1 * error2]). shared refers only to the
    outsider source. All rates and means are strictly interior except for
    the timing coupling and signed error product, subject to the atom checks.

    Keys are final (R,F2,F3), site2 (R,F2,Y21,Y22), site3 (R,F3,Y31,Y32).
    Each cell is a tuple of integer signs with a Fraction probability.
    """
    if type(shared) is not bool:
        raise TypeError("shared must be a bool")
    rates = _vector(physical, 5, "physical")
    _strict(rates, "switch and copy rates")
    channel2, channel3 = _channel(site2), _channel(site3)
    finals, latent2, latent3 = _physical(rates, shared)
    return {"final": finals, "site2": _reports(latent2, channel2), "site3": _reports(latent3, channel3)}
