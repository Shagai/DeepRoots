"""Build and audit the theorem, then cross-check its numerical certificate.

No random sampling, no real language data. Python 3.11+, standard library only.
The default command also asks Lean to replay the entire import closure.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import re
import subprocess
from typing import TypeVar

ROOT = Path(__file__).resolve().parents[1]
Q = Fraction
RATES = ((1, 2), (2, 3), (3, 5), (3, 4), (4, 5))
DENOMINATOR = 2**6 * 4 * prod(b for _, b in RATES)
K = TypeVar("K")


def require(ok: bool, message: str) -> None:
    if not ok:
        raise RuntimeError(message)


def output(*args: str) -> str:
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def call(*args: str) -> None:
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def revisions() -> None:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = manifest["packages"]
    require(len(packages) == 9, "Unexpected dependency count")
    for entry in packages:
        directory = ROOT / manifest["packagesDir"] / entry["name"]
        rev = output("git", "-C", str(directory), "rev-parse", "HEAD")
        require(rev == entry["rev"], f"Wrong revision for {entry['name']}")
        changes = output(
            "git", "-C", str(directory), "status", "--porcelain", "--untracked-files=no"
        )
        require(not changes, f"Tracked dependency changes in {entry['name']}")
    print("All nine dependency commits match the manifest.")


def weights(
    members: int,
) -> tuple[Counter[str], Counter[tuple[str, int, int]], list[int]]:
    """Enumerate 4,096 assignments of twelve bits with integer multiplicities."""
    words: Counter[str] = Counter()
    rich: Counter[tuple[str, int, int]] = Counter()
    agrees = [0, 0, 0]
    for raw in product((0, 1), repeat=12):
        source, transfer = raw[:2]
        before = list(raw[2:7])
        switches = raw[7:]
        weight = 1 if transfer else 3
        for i, (a, b) in enumerate(RATES):
            weight *= a if switches[i] else b - a
            if i < members and switches[i]:
                before[i] = source
        after = before.copy()
        for i in range(members, 5):
            if switches[i]:
                after[i] = source
        if transfer:
            after[4] = after[0]
        word = "".join(map(str, after))
        words[word] += weight
        rich[word, before[1], before[2]] += weight
        for i in range(1, 4):
            if before[i] == after[0]:
                agrees[i - 1] += weight
    return words, rich, agrees


def require_same(actual: Counter[K], expected: Counter[K], name: str) -> None:
    for key in actual.keys() | expected.keys():
        require(actual[key] == expected[key], f"{name}, disagreement at {key}")


Rich = tuple[str, int, int]
TIMES = (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
ERRORS = (Q(0), Q(1, 10), Q(1, 4), Q(1, 2))


def measured(before: Counter[Rich], u: Q, e: Q) -> dict[Rich, Q]:
    """Marginalize over independent timing and flip flags using integer weights."""
    d, k = u.denominator, e.denominator
    flags = []
    for early, flip in product((0, 1), repeat=2):
        date = u.numerator if early else d - u.numerator
        error = e.numerator if flip else k - e.numerator
        flags.append((early, flip, date * error))
    out: Counter[Rich] = Counter()
    for (word, old2, old3), n in before.items():
        for (i, f, a), (j, g, b) in product(flags, repeat=2):
            bit2 = (old2 if i else int(word[1])) ^ f
            bit3 = (old3 if j else int(word[2])) ^ g
            out[word, bit2, bit3] += n * a * b
    denom = DENOMINATOR * (d * k) ** 2
    require(sum(out.values()) == denom, "Reading law has the wrong total")
    return {key: Q(count, denom) for key, count in out.items() if count}


def agree(law: dict[Rich, Q], ref: int, bit: int) -> Q:
    return sum((p for z, p in law.items() if int(z[0][ref]) == z[bit]), Q(0))


def check_readings(observations: dict[int, Counter[Rich]]) -> None:
    separated = 0
    for u, e in product(TIMES, ERRORS):
        laws = {n: measured(x, u, e) for n, x in observations.items()}
        require(laws[3] == laws[5], "Extra source group should still tie")
        pairs = [(agree(laws[n], 0, 1), agree(laws[n], 0, 2)) for n in (1, 2, 5)]
        # Test each labeled measurement as well as their aggregate separation.
        for members, pair in zip((1, 2, 5), pairs, strict=True):
            for site, delta in ((2, Q(1, 6)), (3, Q(3, 20))):
                factor = Q(1) if site <= members else 1 - u
                expected = Q(1, 2) + (1 - 2 * e) * factor * delta
                require(
                    pair[site - 2] == expected,
                    f"Position {site} with {members} members, u={u}, e={e}",
                )
        gap = min(
            max(abs(a - c), abs(b - d)) for (a, b), (c, d) in combinations(pairs, 2)
        )
        require(gap == Q(3, 20) * u * abs(1 - 2 * e), "Incorrect separation")
        if u and e != Q(1, 2):
            require(len(set(pairs)) == 3, "Expected three distinct signatures")
            separated += 1
        else:
            require(laws[1] == laws[2] == laws[5], "Expected equal measured laws")
    require(separated == 12, "Unexpected grid result")
    for n, u, e, own in [(1, Q(1, 2), Q(0), Q(5, 6)), (5, Q(1), Q(1, 4), Q(3, 4))]:
        law = measured(observations[n], u, e)
        require(
            (agree(law, 0, 1), agree(law, 0, 2), agree(law, 1, 1))
            == (Q(7, 12), Q(23, 40), own),
            "Unequal-quality example",
        )
    print(
        "120 labeled agreements matched in 20 settings, with 12 separations and 8 ties."
    )
    print("Equal summaries with differing whole laws confirmed for unequal quality.")


def compare(text: str) -> None:
    table: Counter[str] = Counter()
    for line in text.splitlines():
        require(
            re.fullmatch(r"[01]{5} [1-9][0-9]*", line) is not None, "Malformed Lean row"
        )
        word, units = line.split()
        require(word not in table, f"Duplicate row {word}")
        table[word] = int(units)
    require(
        len(table) == 32 and sum(table.values()) == DENOMINATOR == 153600, "Wrong total"
    )
    expected = {
        1: (Q(1, 2), Q(1, 2), Q(1, 2)),
        2: (Q(2, 3), Q(1, 2), Q(1, 2)),
        5: (Q(2, 3), Q(13, 20), Q(11, 16)),
        3: (Q(2, 3), Q(13, 20), Q(1, 2)),
    }
    observations: dict[int, Counter[Rich]] = {}
    for size, profile in expected.items():
        words, observations[size], counts = weights(size)
        require_same(words, table, f"Source group of size {size}")
        require(
            tuple(Q(n, DENOMINATOR) for n in counts) == profile, f"Early margins {size}"
        )
    require_same(observations[3], observations[5], "Enriched observations")
    check_readings(observations)
    for i in range(5):
        ones = sum(n for w, n in table.items() if w[i] == "1")
        require(2 * ones == DENOMINATOR, f"Marginal {i + 1}")
    first_pair = sum(n for w, n in table.items() if w[0] == w[1])
    require(Q(first_pair, DENOMINATOR) == Q(2, 3), "First pair")
    tv = sum(abs(Q(n, DENOMINATOR) - Q(1, 32)) for n in table.values()) / 2
    require(tv == Q(4213, 9600), "Total variation")
    print(
        "32 exact masses matched for four source groups, including the three main cases."
    )
    print(
        "Fair marginals, first pair, total variation, earlier agreements and remaining tie matched."
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--quick", action="store_true", help="Omit the additional fresh kernel replay"
    )
    parser.add_argument(
        "--cache",
        action="store_true",
        help="Fetch the Mathlib cache for the project's imports before building",
    )
    args = parser.parse_args()
    version = output("lean", "--version")
    require(
        "commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b," in version,
        "Use the official pinned Lean release",
    )
    require("version 4.28.0," in version, "Use the pinned Lean 4.28.0 toolchain")
    print(version, flush=True)
    if args.cache:
        # Pass the direct Mathlib roots to its cache, which resolves transitive imports.
        roots = sorted(
            {
                name
                for path in (ROOT / "DeepRoots").glob("*.lean")
                for name in re.findall(
                    r"^import (Mathlib\.[.\w]+)$",
                    path.read_text(encoding="utf-8"),
                    re.M,
                )
            }
        )
        require(len(roots) == 11, "Check the Mathlib import list")
        call("lake", "exe", "cache", "get", *roots)
    call("lake", "build", "DeepRoots")
    revisions()
    audit = output("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    print(audit, flush=True)
    require(
        re.search(r"Audit passed for [1-9]\d* declarations across 9 modules\.", audit)
        is not None,
        "Missing audit result",
    )
    compare(
        output(
            "lake",
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "scripts/Export.lean",
        )
    )
    if args.quick:
        print("Quick checks passed. Additional kernel replay skipped.")
    else:
        call("lake", "env", "leanchecker", "--fresh", "-v", "DeepRoots")
        print("Full checks passed, including fresh kernel replay.")


if __name__ == "__main__":
    main()
