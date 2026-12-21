"""Independent threshold check from Three/Cells.lean alone. See the paper appendix."""

from __future__ import annotations

import json
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil, comb, factorial, floor, isqrt

import re
from pathlib import Path

CELLS = Path(__file__).resolve().with_name("Three") / "Cells.lean"
N = 180224


def insist(ok: bool, label: str) -> None:
    if not ok:
        raise ValueError(label)


def sign(i: int, j: int) -> int:
    return 1 if (i >> j) & 1 else -1


def counts() -> list[tuple[int, int]]:
    table: list[tuple[int, int]] = []
    for bits, a, b in re.findall(
        r"^  \| ([a-z, ]+) => \((\d+), (\d+)\)$", CELLS.read_text("utf-8"), re.M
    ):
        i = len(table)
        expected = ["true" if sign(i, j) == 1 else "false" for j in range(5)]
        insist(bits.split(", ") == expected, "bit order")
        table.append((int(a), int(b)))
    insist(len(table) == 32 and table[::-1] == table, "cardinality or symmetry")
    for law in zip(*table, strict=True):
        insist(sum(law) == N and min(law) > 0, "probability")
    return table


S = 1 << 168
T = 80
K = 4096
L = 1 << 24
N0 = 3_500_000


def up(x: int, y: int) -> int:
    return -((-x) // y)


@dataclass(frozen=True, slots=True)
class Band:
    """Integer endpoints in units of 1/S, always rounded away from the interior."""

    l: int
    h: int

    def __post_init__(self) -> None:
        insist(self.l <= self.h, "empty interval")

    def __add__(self, other: Band) -> Band:
        return Band(self.l + other.l, self.h + other.h)

    def __neg__(self) -> Band:
        return Band(-self.h, -self.l)

    def __sub__(self, other: Band) -> Band:
        return self + (-other)

    def __mul__(self, other: Band) -> Band:
        a, b, x, y = self.l, self.h, other.l, other.h
        v = (a*x, a*y, b*x, b*y)
        return Band(min(v) // S, up(max(v), S))

    def ratio(self, a: int, b: int) -> Band:
        insist(a >= 0 and b > 0, "invalid ratio")
        return Band((self.l * a) // b, up(self.h * a, b))

    def __truediv__(self, other: Band) -> Band:
        insist(other.l > 0, "nonpositive divisor")
        return self * Band(S*S // other.h, up(S*S, other.l))

    def show(self) -> list[str]:
        scale = 10**18
        def dec(x: int) -> str:
            return f"{x // scale}.{x % scale:018d}"
        insist(self.l > 0, "display requires a positive lower bound")
        return [dec(self.l * scale // S), dec(up(self.h * scale, S))]


def enclose(x: F, err: F = F(0)) -> Band:
    return Band(floor((x - err) * S), ceil((x + err) * S))


ZERO, ONE = Band(0, 0), Band(S, S)
Complex = tuple[Band, Band]


def log_ratio(a: int, b: int) -> Band:
    t = F(a-b, b)
    insist(abs(t) <= F(1, 8), "large logarithm argument")
    v = -sum(((-t)**j / j for j in range(1, 65)), F())
    return enclose(v, abs(t)**65 / (65 * (1 - abs(t))))


def circle() -> Band:
    def term(j: int) -> F:
        return F(6 * comb(2*j, j), (2*j + 1) * 2**(4*j + 1))
    return enclose(sum((term(j) for j in range(96)), F()), term(96) * F(4, 3))


def times(a: Complex, b: Complex) -> Complex:
    x, y = a
    u, v = b
    return x*u - y*v, x*v + y*u


def rotate(theta: Band) -> Complex:
    insist(max(abs(theta.l), abs(theta.h)) * 100 <= S, "large rotation")
    p, q, term = ONE, ZERO, ONE
    for j in range(1, 24):
        term = (term * theta).ratio(1, j)
        if j % 2:
            q = q + (term if j % 4 == 1 else -term)
        else:
            p = p + (term if j % 4 == 0 else -term)
    pad = enclose(F(), F(1, 100**24 * factorial(24)))
    return p + pad, q + pad


def real_power(a: Complex, n: int) -> Band:
    result = (ONE, ZERO)
    while n:
        if n % 2:
            result = times(result, a)
        n //= 2
        if n:
            a = times(a, a)
    return result[0]


def separate(phases: list[Band], weights: list[Band]) -> int:
    """Cover all [K,L) by intervals separated from an integer on one axis."""
    tests = []
    for u, w in zip(phases[1:], weights[1:], strict=True):
        delta = u - phases[0]
        if delta.h < 0:
            delta = -delta
        if delta.l <= 0:
            continue
        # In grid units, rounded up before doubling.
        b = isqrt((40*S**4) // (8*N0*weights[0].l*w.l)) + 1
        tests.append((delta.l, delta.h, 2*b))
    i, jumps = K, 0
    while i < L:
        stop = i - 1
        for lo, hi, margin in tests:
            k, rem = divmod(i * lo, S)
            if rem >= margin:
                stop = max(stop, ((k+1) * S - margin) // hi)
        insist(stop >= i, f"uncovered frequency {i}")
        jumps += 1
        i = stop + 1
    return jumps


def spectrum(table: list[tuple[int, int]]) -> tuple[int, list[tuple[Band, Complex]]]:
    """Use 16 antipodal pairs. Retain all distinct rows, including equal ratios."""
    insist(table == table[::-1] and len(table) == 32, "antipodal pairing")
    masses, phases = [], []
    for a, b in table[:16]:
        t = isqrt(4*a*b*S*S) // N
        masses.append(Band(t, t + 1))
        phases.append(log_ratio(b, a).ratio(1, T))
    jumps = separate(phases, masses)
    pi = circle()
    steps = [rotate((pi * freq).ratio(2, 1)) for freq in phases]
    terms = [(w, ZERO) for w in masses]
    spectrum_values = []
    for m in range(K):
        factor = (ONE.ratio(T, 1) / (ONE.ratio(T*T, 4) + (pi*pi).ratio(4*m*m, 1)))
        spec_m = sum((a for a, _ in terms), ZERO), sum((b for _, b in terms), ZERO)
        spectrum_values.append((factor if m else factor.ratio(1, 2), spec_m))
        terms = [times(entry, step) for entry, step in zip(terms, steps, strict=True)]
    return jumps, spectrum_values


def vector(n: int, coeffs: list[tuple[Band, Complex]]) -> Band:
    insist(n >= N0, "below phase certificate")
    result = sum((c * real_power(z, n) for c, z in coeffs), ZERO)
    tiny = F(3, 8)**40
    tail = F(T, 36) * (2*tiny + F(2*K, L*L))
    return result + enclose(F(), tail) - Band(0, ceil(S*tiny/(1-tiny)))


def binomial(n: int, k: int, a: int) -> tuple[Band, Band]:
    """Bound both sides of cutoff k relative to the mass at k."""
    b = N - a
    def side(direction: int) -> Band:
        v, total = ONE, ZERO
        j = k
        while 0 <= j + direction <= n:
            x, y = ((n-j)*a, (j+1)*b) if direction == 1 else (j*b, (n-j+1)*a)
            v = v.ratio(x, y)
            j += direction
            total = total + v
            if v.h < (S >> 115) and x <= y:
                return total + Band(0, n * v.h)
        return total
    lower, upper = side(-1), ONE + side(1)
    norm = lower + upper
    return lower / norm, upper / norm


def product_risk(n: int, a: int, b: int) -> Band:
    left, right = log_ratio(N-a, N-b), log_ratio(b, a)
    slope = left + right
    threshold = left.ratio(n, 1) / slope
    k = threshold.l // S + 1
    insist((k-1)*S < threshold.l and threshold.h < k*S, "cutoff")
    return (binomial(n, k, a)[1] + binomial(n, k, b)[0]).ratio(1, 2)


def run() -> dict[str, object]:
    table = counts()
    plus_a, plus_b = (sum(w for i, w in enumerate(column) if (i & 27).bit_count() % 2 == 0)
                      for column in zip(*table, strict=True))
    insist(0 < plus_a < plus_b < N, "product ordering")
    jumps, coeffs = spectrum(table)
    answers = {}
    for label, candidates in (("vector", (3592694, 5918376)), ("fourth_product", (5767873, 9501627))):
        result = {}
        for denom, n in zip((10, 20), candidates, strict=True):
            errors = [vector(m, coeffs) if label == "vector" else product_risk(m, plus_a, plus_b)
                      for m in (n-1, n)]
            insist(errors[0].l * denom > S >= errors[1].h * denom, f"threshold {label} {n}")
            result[f"1/{denom}"] = {
                "n": n, "predecessor": errors[0].show(), "sufficient": errors[1].show(),
            }
        answers[label] = result
    return {"coverage_blocks": jumps, "T": T, "K": K, "L": L, "n0": N0, "risk": answers}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
