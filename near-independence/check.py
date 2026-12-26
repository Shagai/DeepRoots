"""Recompute the strict finite example. Optionally compile and replay the Lean proofs."""

from __future__ import annotations

import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

# With python3 -IB the script's directory is absent from the import path.
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from exact import LABELS, Counts, compare, interior, require

TOOLCHAIN = "leanprover/lean4:v4.28.0"
LEAN_COMMIT = "7e01a1bf5c70fc6167d49c345d3bf80596e9a79b"
COLLISION_SHA256 = "63f58b0fbf152145fcaefd1ea59b3031c2b895114ea55085c1485f4fbd547686"
THEOREMS = ("regular", "equalCells", "exactMultipliers", "interiorCollision",
            "firstCounts", "secondCounts")


def count_statements(pair: tuple[Counts, Counts]) -> str:
    """Reconstruct Counts.lean from the two enumerations, including every label."""
    lines = ["import Collision", "", "namespace Joint", "set_option maxRecDepth 4096",
             "set_option maxHeartbeats 3000000", ""]
    for name, counts in zip(("first", "second"), pair, strict=True):
        lines.append(f"theorem {name}Counts :")
        claims = [f"    Joint.{name}.total = {counts.total}"]
        for label, tickets in zip(LABELS, counts.cells, strict=True):
            args = " ".join("true" if i == 1 else "false" for i in label)
            claims.append(f"    Joint.{name}.cell {args} = {tickets}")
        lines.extend((" ∧\n".join(claims) + " := by decide +kernel", ""))
    return "\n".join(lines + ["end Joint", ""])


def sources(pair: tuple[Counts, Counts], folder: Path = HERE) -> dict[str, str]:
    names = ("lean-toolchain", "Collision.lean", "Counts.lean", "Audit.lean")
    files = {name: (folder / name).read_text(encoding="utf-8") for name in names}
    require(files["lean-toolchain"] == TOOLCHAIN + "\n", "changed lean-toolchain")
    digest = sha256(files["Collision.lean"].encode("utf-8")).hexdigest()
    require(digest == COLLISION_SHA256, "changed Collision.lean")
    require(files["Counts.lean"] == count_statements(pair), "counts differ from Counts.lean")
    audit = "import Counts\n" + "".join(f"#print axioms Joint.{t}\n" for t in THEOREMS)
    require(files["Audit.lean"] == audit, "changed Audit.lean")
    return files


def replay(files: dict[str, str]) -> None:
    """Check with the installed toolchain in a fresh directory. No Lake or packages."""
    with TemporaryDirectory(prefix="collision-") as tmp:
        stage = Path(tmp)
        for name, text in files.items():
            (stage / name).write_text(text, encoding="utf-8", newline="\n")
        env = {k: v for k, v in os.environ.items()
               if not k.startswith("LEAN_") and k != "ELAN_TOOLCHAIN"}
        env.update(LEAN_PATH=tmp, LEAN_NUM_THREADS="1")
        # Unlike the default Lean proxy, elan run requires an existing installation.
        prefix = ("elan", "run", TOOLCHAIN) if shutil.which("elan") else ()

        def run(*args: str) -> str:
            result = subprocess.run((*prefix, *args), cwd=stage, env=env, timeout=600,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    text=True, encoding="utf-8")
            if result.stdout:
                print(result.stdout, end="", flush=True)
            result.check_returncode()
            return result.stdout

        version = run("lean", "--version")
        require(version.startswith("Lean (version 4.28.0, ") and
                version.rstrip().endswith(f", commit {LEAN_COMMIT}, Release)"),
                "expected Lean 4.28.0 release")
        for module in ("Collision", "Counts"):
            output = run("lean", "-j1", "-o", module + ".olean", module + ".lean")
            require(not output, f"unexpected diagnostics for {module}")
        audit = run("lean", "-j1", "Audit.lean")
        expected = [f"'Joint.{t}' does not depend on any axioms" for t in THEOREMS]
        require(audit.splitlines() == expected, "incomplete audit or unexpected axioms")
        for module in ("Collision", "Counts"):
            log = run("leanchecker", "--fresh", "-v", module)
            require(log.splitlines() == [f"replaying {module} with --fresh"],
                    f"unexpected replay report for {module}")


def print_cells(pair: tuple[Counts, Counts]) -> None:
    a, b = pair
    print("  R F2 F3 Y2 Y3      first count                  second count    common probability")
    for label, n, m, p in zip(LABELS, a.cells, b.cells, a.probabilities(), strict=True):
        signs = "  ".join("+" if s == 1 else "-" for s in label)
        print(f"  {signs}   {n:>17}   {m:>29}    {p}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--cells", action="store_true", help="show counts and exact probabilities")
    parser.add_argument("--lean", action="store_true", help="run installed Lean 4.28.0 offline")
    args = parser.parse_args()
    first, second = interior()
    pair = compare(first, second)
    files = sources(pair)
    print("Interior pair with reference switches 1/7 and 1/3 (difference 4/21)")
    print(f"  Multipliers {first.multiplier} and {second.multiplier}")
    print(f"  Ticket totals {pair[0].total} and {pair[1].total}")
    print("  All 32 positive probabilities agree. Both count tables match Counts.lean.")
    if args.cells:
        print_cells(pair)
    if args.lean:
        replay(files)
        print("Lean verified the interior witness and its counts.")
    else:
        print("Lean was skipped. Use --lean to check the proofs.")
    print("The separate proof/build.py checks the theorem for real parameters.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, ArithmeticError, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"Check failed: {error}")
