"""Verify the complete paired-panel results with pinned precompiled libraries.

Use the pinned Lean 4.28.0 binaries directly. Build all ten local modules
from source, check eight theorem contracts and replay Stability with its imports.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PINS = {
    "lean-toolchain": "db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028",
    "lake-manifest.json": "4f26baab14edb3fc14c86bb9acd500e0eda618333b20963e15395109426b39c7",
    "lakefile.toml": "93abd1ad30b81a5e9965fe692363cb8e539f367b35c0795fdc5e3a278d73dcd7",
}
MODULES = {
    "Paired": 180,
    "Extension": 173,
    "Panels": 81,
    "Branches": 29,
    "Transfer": 10,
    "Four": 42,
    "Experiment": 36,
    "Timing": 23,
    "Diameter": 8,
    "Stability": 9
}
SOURCES = {
    HERE / "Paired.lean": "7cdf8180e3377fe16ff67141d5eb3f0fa29415a184d0da7d091abb94a7614fda",
    HERE / "Extension.lean": "fe9364cba8c7c71340ff371496318c0d4e2780ab5a7a7249fbd75d4ece2b78a2",
    HERE / "Panels.lean": "d806a59df60457ca076b5350bf35e48f5bd8cb210cf5637af3daf29abb17b1c9",
    HERE / "Branches.lean": "50bb6ebda05c727b0b496b9364df7476e458f4e19c8a9b3a3f83d95c34b857fd",
    HERE / "Transfer.lean": "bf80764731c151e80f29dc1b064adbffa2733d77c87458ed3988de25526644ee",
    HERE / "Four.lean": "ca50ea9d5c1265e9fd6be10937eab80418312cbf06d2e4222edb6e933c64e6d0",
    HERE / "Experiment.lean": "0ccb653fc0129e27f3ea0bd604e2c5df295f898643948a675dce1aebd88dcdbf",
    HERE / "Timing.lean": "831a97e6aa39464773677de18ce4856056f66a6b1a02d8ef754fb129d320f887",
    HERE / "Diameter.lean": "defc361a6a78ac2330f820bd7011365d1c1204ba911a7366ec185acfbc0ac16b",
    HERE / "Stability.lean": "8be430d8c65b732f509ba2ea6725d3538d091357929ade7fd83f1388acf33506",
    HERE / "Check.lean": "626f2c098a17b196e4821e9fe53f0a35ba5292ae719384ecd1e7750836ea3929",
}
FLAGS = ("-j2", "-M4096", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false")
AXIOMS = "[propext, Classical.choice, Quot.sound]"
ROOTS = (
    "same_bit time_sum error_sum report_sum expand_final expand_latent expand_site "
    "read_site read_observe factor same_law normalized positive retain_eq unobserved_eq "
    "marginal_eq sample_eq no_sharing_test all_cells rates time_install err_install "
    "installed_pmf fixed_finals universal menu distinct sharp"
).split()
EXTRA = [
    "Paired.Experiment.reference",
    "Paired.Experiment.physical",
    "Paired.Experiment.noise",
    "Paired.Experiment.readings",
    "Paired.Experiment.timing",
    "Paired.Experiment.error",
    "Paired.Experiment.promise",
    "Paired.Experiment.named_entry",
    "Paired.Experiment.local_floor",
    "Paired.Experiment.saturated",
    "Paired.Stability.timing_control",
    "Paired.Stability.local_bound",
    "Paired.Stability.min_product",
    "Paired.Stability.comparable",
    "Paired.Stability.diameter",
    "Paired.Stability.stability"
]


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def git(checkout: Path, *args: str) -> str:
    env = {**os.environ, "GIT_OPTIONAL_LOCKS": "0", "GIT_NO_LAZY_FETCH": "1",
           "GIT_TERMINAL_PROMPT": "0"}
    return subprocess.check_output(
        ["git", "-C", checkout, "-c", "core.fsmonitor=false", *args],
        env=env, timeout=20, text=True,
    ).strip()


def libraries(packages: Path) -> list[Path]:
    """Check locked sources. We trust the prebuilt library files."""
    pins: dict[str, bytes] = {}
    for name, digest in PINS.items():
        pins[name] = (HERE / name).read_bytes()
        require(sha256(pins[name]).hexdigest() == digest, f"Wrong pin for {name}")
        print("pin", name, digest)
    paths: list[Path] = []
    for row in json.loads(pins["lake-manifest.json"])["packages"]:
        name, rev = row["name"], row["rev"]
        repo = packages / name
        require((repo / ".git").exists(), f"Missing checkout for {name}")
        require(git(repo, "rev-parse", "HEAD") == rev, f"Unexpected revision for {name}")
        require(not git(repo, "status", "--porcelain", "--untracked-files=no"),
                f"Modified tracked files in {name}")
        lib = repo / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(lib)
        print("dependency", name, rev, "library" if lib.is_dir() else "source only")
    require(bool(paths), "No compiled dependencies")
    return paths


def verify(stage: Path, bins: Path, libs: list[Path]) -> None:
    for path, digest in SOURCES.items():
        contents = path.read_bytes()
        require(sha256(contents).hexdigest() == digest, f"Wrong source for {path.name}")
        (stage / path.name).write_bytes(contents)
        print("source", path.name, digest)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [stage, *libs])),
           "LEAN_NUM_THREADS": "2"}
    for name in ("ELAN_TOOLCHAIN", "LEAN_SYSROOT", "LEAN_SRC_PATH"):
        env.pop(name, None)

    def run(exe: str, *args: str, timeout: int = 150) -> str:
        print("+", exe, *args, flush=True)
        with tempfile.TemporaryFile(dir=stage) as log:
            result = subprocess.run([bins / exe, *args], cwd=stage, env=env,
                                    stdout=log, stderr=subprocess.STDOUT, timeout=timeout,
                                    check=False)
            log.seek(0)
            output = log.read(131073)
        text = output.decode("utf-8", "replace").strip()
        if text:
            print(text, flush=True)
        require(result.returncode == 0 and len(output) <= 131072, "Failed or excessive output")
        return text

    version = run("lean", "--version")
    require("version 4.28.0," in version and
            "7e01a1bf5c70fc6167d49c345d3bf80596e9a79b" in version, "Wrong Lean build")
    for name in MODULES:
        output = run("lean", *FLAGS, "-o", name + ".olean", name + ".lean")
        require(not output, f"Unexpected build output for {name}")
    audit = run("lean", *FLAGS, "Check.lean").splitlines()
    expected = [f"'Paired.Panels.{root}' depends on axioms: {AXIOMS}" for root in ROOTS]
    expected += [f"'{root}' depends on axioms: {AXIOMS}" for root in EXTRA]
    expected += [f"Audited {count} declarations in {name}." for name, count in MODULES.items()]
    expected.append("Transitive axioms " + AXIOMS)
    require(sorted(audit) == sorted(expected), "Unexpected or incomplete audit output")
    replay = run("leanchecker", "--fresh", "-v", "Stability", timeout=720)
    require(replay == "replaying Stability with --fresh", "Unexpected replay output")
    print("Passed 10 modules, 8 contracts, 44 roots, 591 declarations and fresh kernel replay.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    default_bin = (Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) /
                   "toolchains/leanprover--lean4---v4.28.0/bin")
    parser.add_argument("--bin", type=Path, default=default_bin,
                        help="Local Lean 4.28.0 binary directory, without toolchain proxies")
    parser.add_argument("--packages", type=Path, required=True,
                        help="Pinned dependency checkouts with trusted compiled libraries")
    args = parser.parse_args()
    require(sys.version_info >= (3, 11), "Use Python 3.11 or newer")
    bins = args.bin.resolve()
    for exe in ("lean", "leanchecker"):
        require((bins / exe).is_file(), f"Missing local {exe} executable")
    print("environment", platform.python_implementation(), platform.python_version(),
          platform.system(), platform.release(), platform.machine())
    print("source build.py", sha256((HERE / "build.py").read_bytes()).hexdigest())
    libs = libraries(args.packages.resolve())
    with tempfile.TemporaryDirectory(prefix="paired-panels-") as temp:
        verify(Path(temp), bins, libs)


if __name__ == "__main__":
    main()
