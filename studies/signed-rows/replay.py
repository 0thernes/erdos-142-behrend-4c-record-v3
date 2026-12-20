# SPDX-License-Identifier: Apache-2.0
"""Replay the conditional implication from the signed rows to rothNumberNat."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
TARGETS = ("ScaledGW.catalogue", "ScaledGW.reduced_catalogue")
STANDARD = {"Classical.choice", "propext", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    manifest = HERE / "SHA256SUMS"
    names = set()
    for row in manifest.read_text(encoding="utf8").splitlines():
        expected, name = row.split("  ", 1)
        if name in names or name != Path(name).name or name in {".", ".."}:
            raise ValueError(f"Unexpected manifest path {name}")
        file = HERE / name
        if file.is_symlink() or digest(file) != expected:
            raise ValueError(f"Digest mismatch for {name}")
        names.add(name)
    actual = {f.name for f in HERE.iterdir() if f.is_file() and f != manifest}
    required = {"SignedTransfer.pdf", "SignedTransfer.tex", "README.md", "replay.py",
                "Reduced.lean", "Catalogue.lean"}
    if names != actual or not required <= names:
        raise ValueError(f"Unexpected payload: {names ^ actual}, missing {required - names}")
    modules = {f.stem: f for f in HERE.glob("*.lean")}
    if len(modules) != 19:
        raise ValueError("Expected nineteen Lean sources")
    order = []
    pending = set()

    def visit(name):
        if name in pending:
            raise ValueError(f"Cycle through {name}")
        if name in order:
            return
        pending.add(name)
        for dep in re.findall(r"(?m)^\s*import\s+([\w.]+)", modules[name].read_text(encoding="utf8")):
            if dep in modules:
                visit(dep)
            elif dep.split(".")[0] not in ("Mathlib", "Std", "Init", "Lean"):
                raise ValueError(f"Unexpected import {dep}")
        pending.remove(name)
        order.append(name)

    for name in sorted(modules):
        visit(name)
    return digest(manifest), order


def parse(log):
    result = {}
    for name, names in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", log):
        entries = {s.strip() for s in names.split(",") if s.strip()}
        if "choice" in entries:
            entries.remove("choice")
            entries.add("Classical.choice")
        if entries - STANDARD:
            raise ValueError(f"Unexpected axioms for {name}: {entries - STANDARD}")
        result[name] = sorted(entries)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    manifest, order = sources()
    print(f"Source manifest {manifest}. Verified {len(order)} Lean source files.", flush=True)
    if args.sources_only:
        print("No Lean compilation requested.")
        return
    if args.mathlib is None or args.out is None:
        parser.error("Specify --mathlib and --out to compile")
    lib, out = args.mathlib.resolve(), args.out.resolve()
    head = subprocess.check_output(["git", "-C", lib, "rev-parse", "HEAD"], text=True).strip()
    if head != PIN:
        raise ValueError(f"Expected Mathlib {PIN}, got {head}")
    subprocess.run(["git", "-C", lib, "diff", "--exit-code", "--quiet", "HEAD", "--"], check=True)
    deps = [lib] + sorted((lib / ".lake/packages").iterdir())
    paths = [p / ".lake/build/lib/lean" for p in deps]
    if not (paths[0] / "Mathlib").is_dir():
        raise ValueError("Missing Mathlib build")
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(str(p) for p in [out, *paths] if p.is_dir()))
    version = subprocess.check_output(["lean", "--version"], env=env, cwd=out, text=True).strip()
    if not re.search(r"\bversion 4\.35\.0\b", version):
        raise ValueError(version)
    reports = {}
    for mod in order:
        print(f"Compiling {mod}", flush=True)
        cmd = ["lean", "-j1", "-s65536", "-DwarningAsError=true", "-R", HERE,
               "-o", out / (mod + ".olean"), HERE / (mod + ".lean")]
        log = out / (mod + ".log")
        with log.open("wb") as stream:
            subprocess.run(cmd, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)
        reports.update(parse(log.read_text(encoding="utf8")))
    for target in TARGETS:
        if set(reports.get(target, [])) != STANDARD:
            raise ValueError(f"Expected the standard axiom report for {target}")
    if sources() != (manifest, order):
        raise ValueError("Source tree changed during replay")
    result = {"scope": "conditional implication only", "lean": version, "mathlib": PIN,
              "manifest_sha256": manifest, "order": order, "axioms": reports}
    (out / "result.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    print("PASS: both conditional statements compiled. Continuous row tests remain hypotheses.")


if __name__ == "__main__":
    main()
