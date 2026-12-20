# SPDX-License-Identifier: Apache-2.0
"""Replay the standalone Lean files in a built Mathlib checkout, outside lean/."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

REPO = Path(__file__).resolve().parents[1]
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
# Carry.olean is an input to Reset.lean. Always build it first in an empty directory.
REPORTS = {
    "erratum/Cutoff.lean": 3,
    "proxy/Proxy.lean": 4,
    "studies/carry-test/Carry.lean": 8,
    "studies/common-tail/Reset.lean": 7,
    "studies/integer-extraction/Curvature.lean": 10,
    "studies/paired-windows/Pair.lean": 11,
    "studies/signed-transfer/Extraction.lean": 4,
    "studies/signed-transfer/HighInterval.lean": 3,
    "studies/two-regime/capacity/BoxBound.lean": 5,
    "studies/two-regime/geometry/ParitySlices.lean": 6,
    "studies/two-regime/rates/Joint.lean": 9,
    "studies/two-regime/transfer/Retained.lean": 6,
}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def output(*args, cwd, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, encoding="utf-8").strip()


def modules():
    tracked = output("git", "ls-files", "--", "studies/*.lean", "proxy/*.lean",
                     "erratum/*.lean", cwd=REPO)
    # The signed-rows development has its own module graph and replay.py.
    standalone = {name for name in tracked.splitlines() if not name.startswith("studies/signed-rows/")}
    missing = standalone ^ set(REPORTS)
    if missing:
        raise ValueError(f"Update the Lean replay list for {sorted(missing)}")
    imports = set()
    for path in REPORTS:
        src = (REPO / path).read_text(encoding="utf-8")
        imports.update(re.findall(r"(?m)^import (Mathlib\.[\w.]+)$", src))
    return sorted(imports)


def verify(path, log):
    reports = []
    for line in log.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        if not match:
            raise ValueError(f"{path}: unexpected output {line!r}")
        reports.append(match[1])
        if match[2]:
            bad = set(match[2].split(", ")) - ALLOWED
            if bad:
                raise ValueError(f"{path}: {match[1]} uses {sorted(bad)}")
    if len(reports) != REPORTS[path] or len(set(reports)) != len(reports):
        raise ValueError(f"{path}: expected {REPORTS[path]} distinct declarations")
    source = REPO / path
    receipt = source.with_name("lean-check.txt" if source.parent.name in {"proxy", "erratum"} else "axioms.txt")
    if source.name == "HighInterval.lean":
        receipt = source.with_name("high-axioms.txt")
    if receipt.exists() and receipt.read_text(encoding="utf-8").strip() != log:
        raise ValueError(f"{path}: output differs from {receipt.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("--cache", action="store_true", help="fetch transitive imports first")
    args = parser.parse_args()
    root = args.mathlib.resolve()
    if output("git", "rev-parse", "HEAD", cwd=root) != PIN:
        raise ValueError(f"Expected Mathlib {PIN}")
    if output("git", "status", "--porcelain", "--untracked-files=no", cwd=root):
        raise ValueError("Mathlib tracked files are modified")
    deps = modules()
    if args.cache:
        subprocess.run(["lake", "exe", "cache", "get", *deps], cwd=root, check=True)
    packages = [root, *sorted((root / ".lake/packages").iterdir())]
    paths = os.pathsep.join(str(p / ".lake/build/lib/lean") for p in packages if p.is_dir())
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=paths)
    lean = ["lean", "+leanprover/lean4:v4.35.0"]
    version = output(*lean, "--version", cwd=root, env=env)
    print(version, flush=True)
    if "version 4.35.0," not in version:
        raise ValueError("Expected Lean 4.35.0")
    with tempfile.TemporaryDirectory() as temp:
        env["LEAN_PATH"] = temp + os.pathsep + paths
        for path in REPORTS:
            source = REPO / path
            cmd = [*lean, "-j1", "-DwarningAsError=true", "-R", str(source.parent)]
            if source.name == "Carry.lean":
                cmd += ["-o", str(Path(temp) / "Carry.olean")]
            print(path, flush=True)
            result = subprocess.run([*cmd, str(source)], cwd=root, env=env, encoding="utf-8",
                                    stdout=subprocess.PIPE)
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            verify(path, result.stdout.strip())
    print(f"Checked {len(REPORTS)} sources and {sum(REPORTS.values())} dependency reports")


if __name__ == "__main__":
    main()
