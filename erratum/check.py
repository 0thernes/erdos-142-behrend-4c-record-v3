"""Exact diagnostics for the 16 December v3 preprint. Read-only, standard library."""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SHA = "273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def log_bounds(x, terms=24):
    """Bounds from ln(x) = 2 atanh((x-1)/(x+1)), x > 1."""
    require(x > 1, "Expected positive logarithm")
    z = (x - 1) / (x + 1)
    s = sum(2 * z**k / k for k in range(1, 2 * terms, 2))
    return s, s + 2 * z**(2 * terms + 1) / ((2 * terms + 1) * (1 - z**2))


def interval_sqrt(lo, hi, places):
    """Find strict consecutive decimal endpoints by integer square root and verify."""
    from math import isqrt
    scale = 10**places
    n = isqrt((lo.numerator * scale**2) // lo.denominator)
    a, b = Q(n, scale), Q(n + 1, scale)
    require(0 < a**2 < lo <= hi < b**2, "Increase logarithm precision")
    return a, b


def format_fixed(x, places=12):
    scale = 10**places
    whole = (x.numerator * scale) // x.denominator
    require(Q(whole, scale) == x, "Formatting would round")
    return f"{whole // scale}.{whole % scale:0{places}d}"


def conversions():
    table = [
        ("555tery", "0.58050963", "2.5053671906"),
        ("Gu", "0.58051804", "2.505333822"),
        ("Donahue 1", "0.580518344", "2.505332615"),
        ("Kawane", "0.580518375", "2.505332492"),
        ("Donahue 2", "0.580518412", "2.505332346"),
        ("Donahue 3", "0.580518449", "2.505332199"),
    ]
    l2, u2 = log_bounds(Q(2))
    for name, digits, reported in table:
        a, b = log_bounds(1 / Q(digits))
        lo, hi = interval_sqrt(8 * a / u2, 8 * b / l2, 12)
        c, d = interval_sqrt(8 * a, 8 * b, 12)
        require(hi <= Q(reported), f"Headline rounding failed for {name}")
        print(name, digits, format_fixed(lo), "< B <", format_fixed(hi),
              "and", format_fixed(c), "< B_nat <", format_fixed(d))
        if name == "Donahue 2":
            require(lo == Q("2.505332345001"), "Tao v2 decimal issue no longer reproduced")
        if name == "Donahue 3":
            require(Q("2.505332198") < lo and hi == Q("2.505332198192"), "Base two conversion")
            require(d == Q("2.085825874087"), "Natural conversion")


def base_case():
    a, b, c = Q(1, 4), Q(1, 3), Q(5, 12)
    require(Q(1, 6) < a < b < c < Q(1, 2) and a + c == 2*b, "Base case AP")
    print("Nontrivial progression inside Gu's K_1:", a, b, c)


def cutoff(witness):
    n, j0, j1 = 73728, 27172, 31050
    B, r, lam, k = Q(n, 2*j1), Q(j0, n), Q(580518449, 10**9), Q(7, 1000)
    T, beta = 666*B/n, Q(n, 2*j0)
    g = B - beta
    eps, a0, a1 = Q(28, 10**6), Q(267574, 10**6), -Q(151780, 10**6)
    b0, b1, b2 = Q("1.0855"), Q("-0.4335"), Q("-1.9735")
    A = g*r - Q(1, 3)
    require(r > 0 and B*r < Q(1, 2) and beta*r == Q(1, 2) and g < 0, "Unmarked cutoff")
    def p(h):
        u = beta*r/2
        return max(h/2, min(u - Q(1, 4), (T - g*r)/2))
    def branches(h):
        # Gu (3), on the unmarked row with x=r and t'=0.
        left = max(g*r + h, B*r-Q(1, 2)) - Q(1, 3)
        up = min(left + 1, Q(2, 3) + B*r)
        high = -2*left
        low = min(high, Q(2, 3) - 2*B*r)
        return left, up, -k*r, low, high, 2*k*r
    require(p(-k) == p(0) == 0 and branches(-k) == branches(0), "Row inputs differ")
    require(branches(k) != branches(0), "Control: positive memory must alter row inputs")
    def negative_support(s, t):
        return r-t/beta < s < r
    require(not negative_support(r, k) and negative_support(r-k/(2*beta), k),
            "Open correction interval excludes its endpoint and contains its midpoint")
    def slope(x):
        return b0 + b1*x + b2*x*x
    def qplus(s):
        v = g*s - Q(1, 3)
        return (slope(v) + k*(b1 + 2*b2*v)/3 + k*a1*min(s, 0)) / (4*lam)
    lo, hi = A - k, -g/2 - Q(1, 3) + k
    require(lo < hi < 0 and b2*g*g < 0, "Q+ concavity on negative interval")
    vertex = -(b1*g - 2*b2*g/3 + 2*k*b2*g/3 + k*a1)/(2*b2*g*g)
    ccub = max(qplus(lo), qplus(hi), qplus(max(lo, min(hi, vertex)))) / (2*lam)
    qminus = slope(A)/(4*lam)
    require(0 < ccub < 1 and 0 < qminus < 1, "Quadratic and cubic bounds")
    def delta(value):
        sr = (value + k*r*(a0 + a1*A))/(2*lam)
        return k*(sr - k*qminus - eps*k*r - ccub*k*k*r*r)
    require(delta(Q(3, 20)) > Q(8, 10000), "Analytic lower estimate")
    print("g =", g, "r =", r, "p(-kappa) = p(0) = 0")
    print("Both branch intervals and child memories at (r,-kappa) and (r,0) coincide")
    print("Controls passed: h=+kappa changes the row and the interior negative correction is active")
    print("Using W(A_r) >= 3/20, f_-kappa(r) - W(r) > 0.0008")
    if witness is None:
        print("Witness comparison skipped by request")
        return
    raw = witness.read_bytes()
    require(sha256(raw).hexdigest() == SHA, "Unexpected witness SHA-256")
    data = json.loads(raw)
    for key, value in dict(n=n, j0=j0, j1=j1, pieces=18, step=37, kappa=k, lam=lam,
                           b0_sl=b0, b1_sl=b1, b2_sl=b2, alpha0=a0, alpha1=a1, eps_neg=eps).items():
        require(Q(data[key]) == value, "Wrong " + key)
    w = [int(v) for v in data["w_ord"]]
    unit = int(data["unit"])
    require(len(w) == n//2 + j1 + 1 and min(w)*20 >= 3*unit and unit > 0, "Witness range")
    index = n*(A + Q(1, 2))
    i = index // 1
    require(0 <= i < len(w)-1, "Grid range")
    weight = index - i
    value = (w[i]*(1-weight) + w[i+1]*weight)/unit
    diff = delta(value)
    require(lam*diff > 0, "Proposition's RHS must exceed the zero LHS")
    print("Witness SHA-256", SHA)
    print("W(A_r) =", value, "using cell", i, "with weight", weight)
    print("Exact RHS at (r,-kappa) =", lam*diff, "> 0 = LHS")
    print("After setting f_h(r)=W(r) for h<0 the comparison here is 0 >= 0")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--witness", type=Path, default=REPO / "witness_n73728.json")
    parser.add_argument("--analytic-only", action="store_true")
    args = parser.parse_args()
    conversions()
    base_case()
    cutoff(None if args.analytic_only else args.witness)
    print("PASS: local diagnostics only. The full continuous and integer transfer remains outside this test.")


if __name__ == "__main__":
    main()
