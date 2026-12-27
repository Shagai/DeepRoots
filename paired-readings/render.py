"""Build the working paper from scratch. No network or shell escape."""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def render(d: Path, draft: bool) -> bytes:
    for name in ("paper.tex", "references.tex", "figures.py"):
        shutil.copyfile(HERE / name, d / name)
    (d / "checks").mkdir()
    for name in ("results.json", "stability.json"):
        shutil.copyfile(HERE / "checks" / name, d / "checks" / name)
    env = {**os.environ, "TZ": "UTC", "SOURCE_DATE_EPOCH": "1798329600", "FORCE_SOURCE_DATE": "1"}
    for key in ["TEXINPUTS", "TEXMFOUTPUT", "TEXFORMATS", "TEXMFCNF", "TEXMFHOME"]:
        env.pop(key, None)
    subprocess.run([sys.executable, "-IB", "figures.py"], cwd=d, env=env, check=True, timeout=30)
    for _ in range(3):
        run = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
                              "-file-line-error", "paper.tex"], env=env, cwd=d, timeout=90,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(run.stdout.decode("utf-8", "replace")[-2500:])
    log = (d / "paper.log").read_text("utf-8", errors="replace")
    issues = [s for s in log.splitlines() if re.search(
        r"Overfull|Missing character|LaTeX Warning|Package .* Warning|Warning: (?:Token|destination)|pdfTeX warning", s)]
    if issues:
        print("\n".join(issues))
        if not draft:
            raise SystemExit("Inspect the layout and cross-references")
    return (d / "paper.pdf").read_bytes()


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="Replace this directory's PDF after checks")
    mode.add_argument("--preview", type=Path, help="Allow layout warnings and render to this new file")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="paired-paper-") as tmp:
        data = render(Path(tmp), args.preview is not None)
    file = HERE / "paper.pdf"
    if args.preview:
        with args.preview.open("xb") as stream:
            stream.write(data)
    elif args.write:
        file.write_bytes(data)
    elif file.read_bytes() != data:
        raise SystemExit("Different PDF. Check engine, fonts and reportlab version.")
    print("PDF SHA-256", hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()
