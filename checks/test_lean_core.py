# SPDX-License-Identifier: Apache-2.0
"""Regression checks for false positives in the Lean verification step."""
import contextlib
import io
import json
from pathlib import Path
import runpy
from subprocess import CompletedProcess
import unittest


core = runpy.run_path(str(Path(__file__).with_name("lean_core.py")))


def result(status, out="", err=""):
    return CompletedProcess(["lean"], status, out, err)


class AuditTests(unittest.TestCase):
    def test_pinned_compiler(self):
        check = core["check_compiler"]
        check(result(0, core["COMMIT"]))
        for p in [result(0, "unknown"), result(1, core["COMMIT"])]:
            with self.assertRaises(ValueError):
                check(p)

    def test_controls(self):
        check = core["check_control"]
        msg = dict(kind="hasSorry", severity="error", data="declaration uses `sorry`",
                   fileName="<stdin>", pos=dict(line=1, column=8),
                   endPos=dict(line=1, column=14), isSilent=False)
        good = json.dumps(msg)
        check(result(0), False)
        check(result(1, good), True)
        with self.assertRaises(ValueError):
            check(result(1, good), False)
        for p in [result(0, good), result(2, good), result(1), result(1, "missing .olean"),
                  result(1, good, "driver error"), result(1, good + "\n" + good),
                  result(1, json.dumps(dict(msg, kind="unknownModule"))),
                  result(1, json.dumps(dict(msg, severity="warning"))),
                  result(1, json.dumps(dict(msg, pos=dict(line=2, column=8))))]:
            with self.subTest(p=p), self.assertRaises(ValueError):
                check(p, True)

    def test_reports(self):
        path = core["ROOT"] / "VerifyAxioms.lean"
        lines = path.read_text(encoding="utf-8").splitlines()
        sites = [i for i, line in enumerate(lines, 1) if line.startswith("#print axioms ")]
        data = Path(__file__).with_name("core-axioms.txt").read_text(encoding="utf-8")
        rows = [json.dumps(dict(pos=dict(line=i, column=0), severity="information",
                                fileName=path.name, isSilent=False, data=row))
                for i, row in zip(sites, data.splitlines(), strict=True)]
        check = core["check_reports"]
        with contextlib.redirect_stdout(io.StringIO()):
            check(result(0, "\n".join(rows)))
        for altered in [[], rows[1:], rows + rows[:1], rows[1:] + rows[1:2],
                        [rows[0].replace("propext", "sorryAx"), *rows[1:]],
                        [rows[0].replace("Solution.", "Other."), *rows[1:]]]:
            with self.assertRaises(ValueError):
                check(result(0, "\n".join(altered)))


if __name__ == "__main__":
    unittest.main()
