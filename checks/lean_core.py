# SPDX-License-Identifier: Apache-2.0
"""Check the original suite from the lean directory with lake env python3 -I -B."""
import json
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent / "lean"
COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
COUNT = 26
CLOSED = 15
NO_AXIOMS = "does not depend on any axioms"
STANDARD = "depends on axioms: [propext, Quot.sound]"


def invoke(*args, source=None):
    return subprocess.run(
        ["lean", *args], cwd=ROOT, input=source, encoding="utf-8",
        capture_output=True, timeout=180,
    )


def require_status(proc, expected):
    if proc.returncode != expected or proc.stderr.strip():
        raise ValueError(f"Expected exit {expected}, got {proc.returncode}\n"
                         f"{proc.stdout}\n{proc.stderr}")


def check_compiler(proc):
    require_status(proc, 0)
    if (ROOT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.35.0":
        raise ValueError("Check the toolchain pin")
    if proc.stdout.strip() != COMMIT:
        raise ValueError(f"Expected Lean 4.35.0 ({COMMIT}), got {proc.stdout!r}")


def check_control(proc, negative):
    require_status(proc, int(negative))
    if not negative:
        if proc.stdout.strip():
            raise ValueError(f"Unexpected output on valid control: {proc.stdout}")
        return
    # json.loads consumes exactly one message. An unrelated second error must fail.
    msg = json.loads(proc.stdout)
    expected = {
        "severity": "error", "kind": "hasSorry", "data": "declaration uses `sorry`",
        "fileName": "<stdin>", "pos": {"line": 1, "column": 8},
        "endPos": {"line": 1, "column": 14}, "isSilent": False,
    }
    if not isinstance(msg, dict) or any(msg.get(k) != v for k, v in expected.items()):
        raise ValueError(f"Unexpected negative control: {proc.stdout}")


def check_reports(proc):
    require_status(proc, 0)
    expected = (HERE / "core-axioms.txt").read_text(encoding="utf-8").splitlines()
    names = []
    for row in expected:
        match = re.fullmatch(r"'([A-Za-z0-9_.]+)' (.+)", row)
        if not match or match[2] not in (NO_AXIOMS, STANDARD):
            raise ValueError(f"Invalid dependency entry: {row}")
        names.append(match[1])
    if len(names) != COUNT or len(set(names)) != COUNT:
        raise ValueError(f"Expected {COUNT} distinct declarations")
    if sum(row.endswith(NO_AXIOMS) for row in expected) != CLOSED:
        raise ValueError("Unexpected count of axiom-free declarations")
    source = (ROOT / "VerifyAxioms.lean").read_text(encoding="utf-8").splitlines()
    sites = {i: line for i, line in enumerate(source, 1) if line.startswith("#print axioms ")}
    if list(sites.values()) != ["#print axioms " + name for name in names]:
        raise ValueError("The dependency requests differ from the reviewed list")
    reports = {}
    for line in proc.stdout.splitlines():
        msg = json.loads(line)
        pos = msg["pos"]
        i = pos["line"]
        if (msg["severity"] != "information" or msg["isSilent"]
                or Path(msg["fileName"]).name != "VerifyAxioms.lean"
                or pos["column"] != 0 or i not in sites or i in reports):
            raise ValueError(f"Unexpected or duplicate report: {line}")
        reports[i] = msg["data"]
    for i, row in zip(sites, expected, strict=True):
        if reports.get(i) != row:
            raise ValueError(f"Line {i}: expected {row}, got {reports.get(i)}")
    print(f"{COUNT} declarations checked, {CLOSED} axiom-free, "
          f"{COUNT - CLOSED} using propext and Quot.sound")


def run_controls():
    check_compiler(invoke("--githash"))
    for negative, rhs in [(False, "1 := by rfl"), (True, "2 := by sorry")]:
        proc = invoke("-j1", "-DwarningAsError=true", "--json", "--stdin",
                      source=f"theorem tamper : (1 : Nat) = {rhs}\n")
        check_control(proc, negative)
    print("Valid control accepted and placeholder rejected with a single hasSorry error")


if __name__ == "__main__":
    run_controls()
    check_reports(invoke("-j1", "--json", "-DwarningAsError=true", "VerifyAxioms.lean"))
