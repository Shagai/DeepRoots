"""Rebuild the proof in isolation and replay it with the pinned Lean checker."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PINS = {
    "lean-toolchain": "db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028",
    "lake-manifest.json": "e018474c1514e5b1d00ede65588d0cbac5b199f0edebdfae6544269041f56a46",
    "lakefile.toml": "d8d15ba39542b5ffbbd790be94910b2ce60bf13c3804a44fd4e8a6634ce1f2f3"
}
ORDER = (
    "Model Construction Pair Algebra Channels Validity Physical Root Monotone "
    "Prescribed Sampling Calibrated Theorem"
).split()
MODULES = ["Near." + item for item in ORDER] + ["Near"]
ROOTS = (
    "Model.det_zero Model.error_floor Site.timing "
    "Sampling.experiment_expanded experiment_eq experiment_sum "
    "experiment_floor Construction.exists_root Construction.root_unique "
    "Construction.prescribed Construction.same Construction.valid "
    "Construction.gap match_of_experiment_eq calibrated "
    "calibrated_independent below above "
    "near_independence "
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

    version = run("lean", "--version")
    require("version 4.28.0," in version and "7e01a1bf5c70fc6167d49c345d3bf80596e9a79b" in version,
            "Unexpected Lean version")
    for src in files:
        run("lean", *FLAGS, "-o", str(src.with_suffix(".olean")), str(src))
    audit = run("lean", *FLAGS, "Audit.lean")
    require(all(f"'Near.{name}' depends on axioms: {AXIOMS}" in audit.splitlines()
                for name in ROOTS), "Missing root axiom check")
    require(f"Audit passed for 364 declarations across {len(MODULES)} modules." in audit.splitlines()
            and f"Transitive axioms {AXIOMS}" in audit.splitlines(),
            "Missing transitive audit")
    if quick:
        print("Clean build and audit passed. Kernel replay skipped by request.")
        return
    replay = run("leanchecker", "--fresh", "-v", "Near", timeout=900)
    require("replaying Near with --fresh" in replay.splitlines(), "Missing replay marker")
    print("Clean build, contract checks, transitive audit and fresh kernel replay passed.")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packages", type=Path, default=HERE / ".lake/packages",
                    help="Already built dependency checkouts matching lake-manifest.json")
    ap.add_argument("--quick", action="store_true", help="Skip fresh kernel replay")
    args = ap.parse_args()
    libs = cache(args.packages.resolve())
    with tempfile.TemporaryDirectory(prefix="near-") as temp:
        verify(Path(temp), libs, args.quick)


if __name__ == "__main__":
    main()
