"""Lower only epsilon minus. The old normalized test permits this value."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent.parent
WITNESS = ROOT / "witness_n73728.json"
DIGEST = "273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc"
LIMIT = Fraction(26, 10**6)


def rejected_by_proxy(test, expected):
    try:
        test()
    except AssertionError as exc:
        if str(exc) != expected:
            raise
        print("PASS: rejected 26/1000000 at", expected)
        return
    raise RuntimeError("Expected rejection by the normalized negative proxy")


def main():
    raw = WITNESS.read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Unexpected input witness")
    data = json.loads(raw)
    if not (Fraction(data["eps_pos"]) == Fraction(data["eps_neg"]) == Fraction(28, 10**6)):
        raise ValueError("Unexpected reference epsilon")
    primary = runpy.run_path(str(ROOT / "verify.py"))["verify_existing_witness"]
    blind = runpy.run_path(str(ROOT / "verify_independent.py"))["blind_verify"]
    rejected_by_proxy(
        lambda: primary(data["w_ord"], data["h_knots"], eps_n_v=LIMIT),
        "signed eps_neg bound failed",
    )
    rejected_by_proxy(
        lambda: blind(WITNESS, mutate_fn=lambda d: d.update(eps_neg=str(LIMIT)),
                      expected_sha256=DIGEST, verbose=False),
        "eps_neg",
    )


if __name__ == "__main__":
    main()
