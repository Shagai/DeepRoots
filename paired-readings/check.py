"""Replay all numerical examples from the paper. Python 3.11+, standard library."""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from checks import calculate, stability, test_paired  # noqa: E402


def check(name: str, data: object) -> None:
    expected = HERE/"checks"/(name+".json")
    if (json.dumps(data, default=str, indent=2)+"\n").encode() != expected.read_bytes():
        raise SystemExit(f"Exact replay differs from {expected.name}")
    print("Matched", expected.name)


def show(e: Q, cells: bool) -> None:
    witness = calculate.four(e)
    print(f"Initial early probability {e}. All four models give the same 40 probabilities.")
    print("Site 2    Site 3       x      r2      r3      t2      t3")
    for d in witness["inputs"]:
        choices = []
        for key in ("site2", "site3"):
            u, v, p, q, r, k = d[key]
            if (p == u*v) == (q*r == k):
                raise ValueError("Unexpected dependence in a named choice")
            choices.append("Timing" if p == u*v else "Errors")
        print(f"{choices[0]:10}{choices[1]:8}"+"".join(f"{str(x):>8}" for x in d["physical"]))
    print("Smallest observed probability", witness["min_cell"])
    print("Largest relative timing and error departures", witness["max_timing"], witness["max_error"])
    if cells:
        print("Sign order: R F2 F3 or R Fi Yi1 Yi2")
        print(json.dumps(witness["panels"], indent=2))


def main() -> None:
    if sys.version_info < (3, 11):
        raise SystemExit("Use Python 3.11 or newer")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cells", action="store_true", help="Also print each labelled probability")
    p.add_argument("--early", type=Q, default=Q(1, 2), help="Rational 0 < e <= 1/2, for example 1/100")
    args = p.parse_args()
    if not 0 < args.early <= Q(1, 2):
        p.error("Use an exact fraction in (0, 1/2]")
    show(args.early, args.cells)
    check("results", calculate.calculate())
    check("stability", {"floor_for_coefficient": Q(1, 4),
                        "comparisons": [stability.families(t) for t in stability.SCALES]})
    tests = unittest.defaultTestLoader.loadTestsFromModule(test_paired)
    if tests.countTestCases() != 12 or not unittest.TextTestRunner().run(tests).wasSuccessful():
        raise SystemExit("Missing or failed test")
    print("Checked the panel counts, exact inverse, projections and stability examples.")


if __name__ == "__main__":
    main()
