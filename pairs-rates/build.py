"""Rebuild the proof in isolation and replay it with the pinned Lean checker."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PINS = {
    "lean-toolchain": "db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028",
    "lake-manifest.json": "9d683da1777332e50c305730700acf9a71449fa753b9e97a73f6076ec086ecf1",
}
ORDER = (
    "Model Moments Raw Instrument Primitive Kernel Expand Law Tensor Marginal "
    "Extract Inverse Example Geometry Bounds MotionChannels Motion Classify Identification Cells "
    "Testing Attenuation Floor Distance Detectability Coordinate Contrast"
).split()
MODULES = ["Three." + item for item in ORDER] + ["Three"]
ROOTS = (
    "Instrument.valid_use Instrument.decode Instrument.boundary Site.valid_channel Site.encode "
    "Draw.experiment_eq probability two_iff_three groups two_more nonshared identification "
    "alternatives fourth_needed Example.cell_counts Example.one_draw "
    "Testing.optimal Testing.lower Testing.upper Testing.repeat_affinity Testing.sandwich "
    "Weak.endpoints Weak.coincide Weak.difference Weak.separation Weak.one_draw "
    "Weak.resources Weak.no_uniform_budget Coordinate.fixed contrast_suffices"
).split()
FLAGS = ("-j2", "-M4096", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false")
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def git(repo: Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", repo, *args], env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"},
        timeout=30, text=True,
    ).strip()


def cache(packages: Path) -> list[Path]:
    for path, digest in PINS.items():
        require(hashlib.sha256((HERE / path).read_bytes()).hexdigest() == digest,
                "Unexpected pin for " + path)
    libs: list[Path] = []
    for row in json.loads((HERE / "lake-manifest.json").read_bytes())["packages"]:
        repo = packages / row["name"]
        require(repo.is_dir() and repo.joinpath(".git").exists(), "Missing checkout " + row["name"])
        require(git(repo, "rev-parse", "HEAD") == row["rev"], "Wrong revision " + row["name"])
        require(not git(repo, "status", "--porcelain", "--untracked-files=no"),
                "Modified tracked files in " + row["name"])
        print("dependency", row["name"], row["rev"])
        lib = repo / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    return libs


def verify(stage: Path, libs: list[Path], quick: bool) -> None:
    files = [Path(s.replace(".", "/") + ".lean") for s in MODULES]
    local = {p.relative_to(HERE) for p in HERE.rglob("*.lean")
             if ".lake" not in p.relative_to(HERE).parts}
    require(local == set(files) | {Path("Audit.lean")}, "Unexpected Lean source set")
    for src in [Path("lean-toolchain"), *files, Path("Audit.lean")]:
        (stage / src).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(HERE / src, stage / src)
        print("source", src, hashlib.sha256((stage / src).read_bytes()).hexdigest())
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [stage, *libs])),
           "LEAN_NUM_THREADS": "2"}
    for name in ("ELAN_TOOLCHAIN", "LEAN_SYSROOT", "LEAN_SRC_PATH"):
        env.pop(name, None)

    def run(*args: str, timeout: int = 180) -> str:
        print("+", *args, flush=True)
        with tempfile.TemporaryFile(dir=stage) as log:
            result = subprocess.run(args, cwd=stage, env=env, stdout=log, stderr=subprocess.STDOUT,
                                    timeout=timeout, check=False)
            log.seek(0)
            out = log.read(131073).decode("utf-8", "replace").strip()
        if out:
            print(out, flush=True)
        require(result.returncode == 0 and len(out) < 131072, "Failed or excessive output")
        return out

    require("version 4.28.0," in run("lean", "--version"), "Unexpected Lean version")
    for src in files:
        run("lean", *FLAGS, "-o", str(src.with_suffix(".olean")), str(src))
    audit = run("lean", *FLAGS, "Audit.lean")
    require(all(f"'Three.{name}' depends on axioms: {AXIOMS}" in audit.splitlines()
                for name in ROOTS), "Missing root axiom check")
    require(re.search(rf"Audit passed for [1-9]\d* declarations across {len(MODULES)} modules\.",
                      audit) is not None and f"Transitive axioms {AXIOMS}" in audit.splitlines(),
            "Missing transitive audit")
    if quick:
        print("Clean build and audit passed. Kernel replay skipped by request.")
        return
    replay = run("leanchecker", "--fresh", "-v", "Three", timeout=900)
    require("replaying Three with --fresh" in replay.splitlines(), "Missing replay marker")
    print("Clean build, contract checks, transitive audit and fresh kernel replay passed.")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packages", type=Path, default=HERE / ".lake/packages",
                    help="Already built dependency checkouts matching lake-manifest.json")
    ap.add_argument("--quick", action="store_true", help="Skip fresh kernel replay")
    args = ap.parse_args()
    libs = cache(args.packages.resolve())
    with tempfile.TemporaryDirectory(prefix="three-") as temp:
        verify(Path(temp), libs, args.quick)


if __name__ == "__main__":
    main()
