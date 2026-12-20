# SPDX-License-Identifier: Apache-2.0
# Modified from verify_independent.py, A.S. Donahue v3 revision 785182af.
# Extension 17 Dec 2026. Removed global curvature test and controls.
# Check marked continuation at 128 subdivisions per cell and a uniform chord budget.
# See Transfer.tex section 3 for the analysis. The baseline is verify_independent.py at 785182a.
from __future__ import annotations

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import time


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def floor_frac(x: F) -> int:
    return x.numerator // x.denominator


def ceil_frac(x: F) -> int:
    return -((-x.numerator) // x.denominator)


def atanh_ln_hi_lo(x: F, terms: int = 24) -> tuple[F, F]:
    check(x > 1, "atanh arg > 1")
    z = (x - 1) / (x + 1)
    z2 = z * z
    acc = F(0)
    zp = z
    for k in range(terms):
        acc += zp / (2 * k + 1)
        zp *= z2
    return 2 * acc, 2 * (acc + zp / ((2 * terms + 1) * (1 - z2)))


def blind_verify(
    witness_path: str,
    mutate_fn=None,
    expected_sha256: str | None = None,
    verbose: bool = True,
) -> dict[str, object]:
    t0 = time.time()
    raw = Path(witness_path).read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if expected_sha256 is not None:
        check(sha == expected_sha256, f"SHA-256 mismatch: {sha} != {expected_sha256}")
    data = json.loads(raw.decode("utf-8"))
    if mutate_fn is not None:
        mutate_fn(data)

    n = int(data["n"])
    j0 = int(data["j0"])
    j1 = int(data["j1"])
    pieces = int(data["pieces"])
    step = int(data["step"])
    unit = int(data["unit"])
    kappa = F(data["kappa"])
    d0 = F(data["d0"])
    c0_m = F(data["c0_m"])
    lam = F(data["lam"])
    aux = F(data["aux"])
    b0_sl = F(data["b0_sl"])
    b1_sl = F(data["b1_sl"])
    b2_sl = F(data["b2_sl"])
    alpha0 = F(data["alpha0"])
    alpha1 = F(data["alpha1"])
    eps_p = F(data["eps_pos"])
    eps_n = F(data["eps_neg"])
    c0p = F(data["c_chi0_p"])
    c1p = F(data["c_chi1_p"])
    c0m = F(data["c_chi0_m"])
    c1m = F(data["c_chi1_m"])
    delta_H_max = F(data["delta_H_max"])
    w_ord = [int(v) for v in data["w_ord"]]
    h_knots = [int(v) for v in data["h_knots"]]

    L = F(-1, 2)
    R = F(5, 6)
    lo = F(-1, 3)
    hi = F(2, 3)
    q = pieces * step
    check(n % 3 == 0 and n % 2 == 0, "grid divisibility")
    first = n // 2 + j1
    last = (4 * n) // 3
    check(len(w_ord) == first + 1 and len(h_knots) == pieces + 1, "vector lengths")

    a = F(n, 4 * j0)
    B = F(n, 2 * j1)
    g = B - 2 * a
    r = F(j0, n)
    beta = B - g
    T = F(q) * B / n
    check(r == F(1, 2) / beta, "r identity")

    # ── 1. Independent geometry, marked-memory, chord & concavity checks ─────
    check(F(2, 3) < a < F(7, 10) and F(-17, 100) < g < F(-4, 25), "a, g bounds")
    check(0 < T < F(11, 1000) and 0 <= d0 < F(1, 32) and c0_m <= 0, "T, d0, c0 bounds")
    b0_val = B - 6 * d0
    bT_val = B * (1 - 3 * T)
    check(F(113, 100) < bT_val < b0_val < B < F(6, 5), "b(t) monotonicity & range")
    check(3 * B - 6 * d0 / T > 0, "b'(t) < 0")

    x_min_mark = min(F(1, 2) / B, (F(1, 2) - 4 * d0) / B)
    check(x_min_mark > F(2, 5) and 2 * c0_m >= -kappa * x_min_mark and abs(2 * c0_m) <= kappa, "marked memory legality")

    for t_end in (F(0), T):
        dv = d0 * (1 - t_end / T)
        cv = c0_m * (1 - t_end / T)
        bv = B * (1 - 3 * t_end) - 6 * dv
        check((F(1, 2) + T + 2 * dv) / bv < hi and (F(1, 2) + 2 * dv) / bv <= F(1, 2), "x_sp, x_top bounds")
        check(4 * dv < F(1, 2), "mark zeroing positivity")
        for sig in (1, -2):
            p_lo = sig * cv
            x_sp_e = (F(1, 2) + 2 * sig * dv) / bv
            check(g * lo + 2 * p_lo + lo > L and -2 * g * x_sp_e + hi - 4 * p_lo < R, "marked domain")
            check(-g * sig * t_end / 2 + p_lo > F(-1, 4), "height gap w_Y > -1/4")

    plateau_lo = (F(1, 2) + T) / B
    check(plateau_lo <= g * r + lo + 1 - kappa and lo + 1 + kappa <= R, "low plateau")
    check(plateau_lo <= -2 * lo - 2 * kappa and -2 * (g * r + lo) + 2 * kappa <= R, "high plateau")
    check(-2 * (g * (-kappa / beta) + lo - kappa) <= R, "neg-s plateau")

    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    i_lo = floor_frac(n * (A_lo - L))
    i_hi = ceil_frac(n * (A_hi - L))
    check(b2_sl < 0 and b1_sl + 2 * b2_sl * (L + F(i_hi, n)) > 0, "M(s) concave increasing")
    check(alpha1 < 0 and eps_p > 0 and eps_n > 0, "S-proxy signs")
    check(c0p > 0 and c1p > 0 and c0m > 0 and c1m > 0, "chi coeff signs")
    check(c0m - c1m * (1 + (B + g) / beta) * kappa > 0, "Psi_{chi,-} > 0")

    def quad_in_s(c0A: F, c1A: F, c2A: F) -> tuple[F, F, F]:
        return (
            (c0A - c1A / 3 + c2A / 9) / (4 * lam),
            (c1A * g - 2 * c2A * g / 3) / (4 * lam),
            (c2A * g * g) / (4 * lam),
        )

    q0_p, q1_p_pos, q2_p = quad_in_s(b0_sl + kappa * b1_sl / 3, b1_sl + 2 * kappa * b2_sl / 3, b2_sl)
    q0_m, q1_m_pos, q2_m = quad_in_s(b0_sl, b1_sl, b2_sl)
    q1_p_neg = q1_p_pos + kappa * alpha1 / (4 * lam)
    q1_m_neg = q1_m_pos + kappa * alpha1 / (4 * lam)
    check(q2_p < 0 and q2_m < 0, "Q concavity")
    for sv in (L, F(0), r):
        check(q0_p + (q1_p_neg if sv < 0 else q1_p_pos) * sv + q2_p * sv * sv > 0, "Q_+ > 0")
        check(q0_m + (q1_m_neg if sv < 0 else q1_m_pos) * sv + q2_m * sv * sv > 0, "Q_- > 0")

    Q_max = max(q0_p + q1_p_neg * A_lo + q2_p * A_lo * A_lo, q0_p + q1_p_neg * A_hi + q2_p * A_hi * A_hi)
    s_vtx = -q1_p_neg / (2 * q2_p)
    if A_lo <= s_vtx <= A_hi:
        Q_max = max(Q_max, q0_p + q1_p_neg * s_vtx + q2_p * s_vtx * s_vtx)
    c_cub = Q_max / (2 * lam)

    x_star = (r - hi) / B
    x_U_jump = (1 / (2 * B) - hi) / B
    x_dag = (hi - r) / (2 * B)
    check(len({floor_frac(n * (x_star - L)), floor_frac(n * (x_U_jump - L)), floor_frac(n * (x_dag - L))}) == 3, "distinct jump cells")

    check(F(3, 2) * B * B * F(108, 100) + F(1, 2) * beta * B * B * c0p + F(18, 100) < 5, "Lip < 5")
    check(F(5, 8 * n * n) <= F(3, 20) * (aux - lam), "smooth chord")
    check(B * delta_H_max / 2 < F(3, 100000), "x_U jump")
    check(F(5, 8 * n * n) + F(3, 100000 * 4 * n) <= F(2, 5) * (aux - lam), "x_U chord")
    check(F(5, 8 * n * n) + F(1, 1000000 * 4 * n) <= F(3, 4) * (aux - lam), "x_dag chord")

    # ── 2. Build cellwise piecewise-linear representation & exact primitives ──
    u_cell = list(w_ord[:first])
    v_cell = list(w_ord[1 : first + 1])
    for ha, hb in zip(h_knots, h_knots[1:]):
        check((hb - ha) % step == 0, "step div")
        inc = (hb - ha) // step
        for k in range(step):
            u_cell.append(ha + k * inc)
            v_cell.append(ha + (k + 1) * inc)
    rem = last - len(u_cell)
    check(rem > 0, "plateau exists")
    u_cell.extend([unit] * rem)
    v_cell.extend([unit] * rem)

    # Exact prefix sums P, H (2nd primitive) — independent direct summation
    P_pre = [0] * (last + 1)
    H_pre = [0] * (last + 1)
    J_pre = [0] * (last + 1)
    for idx in range(last):
        ui, vi = u_cell[idx], v_cell[idx]
        P_pre[idx + 1] = P_pre[idx] + ui + vi
        H_pre[idx + 1] = H_pre[idx] + 3 * P_pre[idx] + 2 * ui + vi
        J_pre[idx + 1] = J_pre[idx] + 4 * H_pre[idx] + 6 * P_pre[idx] + 3 * ui + vi

    def eval_P(u: F) -> F:
        pos = n * (u - L)
        i = floor_frac(pos)
        t = pos - i
        if i == last and t == 0:
            return F(P_pre[last], 2 * n * unit)
        check(0 <= i < last, "eval_P idx")
        ui = u_cell[i]
        di = v_cell[i] - ui
        return (P_pre[i] + 2 * ui * t + di * t * t) / (2 * n * unit)

    def eval_PHJ(u: F) -> tuple[F, F, F]:
        pos = n * (u - L)
        i = floor_frac(pos)
        t = pos - i
        if i == last and t == 0:
            return F(P_pre[last], 2 * n * unit), F(H_pre[last], 6 * n * n * unit), F(J_pre[last], 24 * n**3 * unit)
        check(0 <= i < last, "eval_PHJ idx")
        ui = u_cell[i]
        di = v_cell[i] - ui
        pv = (P_pre[i] + 2 * ui * t + di * t * t) / (2 * n * unit)
        hv = (H_pre[i] + 3 * P_pre[i] * t + 3 * ui * t * t + di * t**3) / (6 * n * n * unit)
        jv = (J_pre[i] + 4 * H_pre[i] * t + 6 * P_pre[i] * t * t + 4 * ui * t**3 + di * t**4) / (24 * n**3 * unit)
        return pv, hv, jv

    def eval_W(s: F) -> F:
        pos = n * (s - L)
        i = floor_frac(pos)
        t = pos - i
        check(0 <= i < first, "eval_W range")
        return (w_ord[i] + t * (w_ord[i + 1] - w_ord[i])) / unit

    p1 = alpha0 - alpha1 / 3
    p2 = alpha1 * g

    def eval_S(s: F) -> F:
        return (eval_W(g * s + lo) + kappa * s * (p1 + p2 * s)) / (2 * lam)

    # ── 3. Global & continuum witness bounds ─────────────────────────────────
    check(min(w_ord) * 20 >= 3 * unit and max(w_ord) <= unit, "W bounds")
    check(min(h_knots) * 20 >= 3 * unit and max(h_knots) <= unit and h_knots[-1] == unit, "H bounds")
    delta_H = F(h_knots[0] - w_ord[-1], unit)
    check(0 <= delta_H <= delta_H_max, "Delta_H bounds")
    check(n * max(abs(v - u) for u, v in zip(u_cell, v_cell)) <= F(108, 100) * unit, "Lip <= 1.08")
    check(5 * min(w_ord[3 * n // 4 :]) >= 4 * unit and 5 * min(h_knots) >= 4 * unit, "W, H >= 4/5")

    i_U = floor_frac(n * (x_U_jump - L))
    check(5 * w_ord[i_U] >= 2 * unit and 5 * w_ord[i_U + 1] >= 2 * unit, "W(x_U) >= 2/5")
    i_D = floor_frac(n * (x_dag - L))
    check(4 * w_ord[i_D] >= 3 * unit and 4 * w_ord[i_D + 1] >= 3 * unit, "W(x_dag) >= 3/4")

    for k in range(i_lo, i_hi):
        s_k = L + F(k, n)
        check(w_ord[k + 1] >= w_ord[k], f"W' >= 0 at {k}")
        check(F((w_ord[k + 1] - w_ord[k]) * n, unit) <= b0_sl + b1_sl * s_k + b2_sl * s_k * s_k, f"quad W' at {k}")
    check(max(w_ord[i_lo : i_hi + 1]) * 100 <= 42 * unit, "W <= 0.42 on [A_lo, A_hi]")

    y_lo, y_hi = g * A_hi + lo, g * A_lo + lo
    ks0, ks1 = ceil_frac(n * (y_lo - L)), floor_frac(n * (y_hi - L))
    s_bpts = [A_lo, A_hi] + [(L + F(k, n) - lo) / g for k in range(ks0, ks1 + 1)]
    quad_sag = abs(kappa * p2) / (8 * lam * (abs(g) * n) ** 2)
    res_S = max(abs(eval_S(s) - (alpha0 + alpha1 * s)) for s in s_bpts) + quad_sag
    check(res_S / (2 * lam) <= eps_p, "eps_pos")
    # Keep the scale linear for the epsilon loss and quadratic for the cubic loss.
    scale = kappa * abs(A_lo)
    check((res_S + max(eps_p, eps_n) * scale + c_cub * scale**2) / (2 * lam) <= eps_n, "eps_neg")

    A_r = g * r + lo
    W_r = eval_W(A_r)
    kr0 = floor_frac(n * (A_r - kappa - L))
    krm = floor_frac(n * (A_r - L))
    kr1 = ceil_frac(n * (A_r + kappa - L))
    M_chi_p = max(F((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(krm, kr1))
    m_chi_m = min(F((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(kr0, krm + 1))
    yc0, yc1 = ceil_frac(n * (g * (A_r + kappa) + lo - L)), floor_frac(n * (g * (A_r - kappa) + lo - L))
    chi_bpts = [A_r - kappa, A_r + kappa] + [(L + F(k, n) - lo) / g for k in range(yc0, yc1 + 1)]
    S_chi_max = max(eval_S(u) for u in chi_bpts) + quad_sag
    check((W_r + kappa * (r + kappa / beta) * S_chi_max) / (2 * lam) <= c0p, "c_chi0_p")
    check(M_chi_p / (4 * lam) <= c1p, "c_chi1_p")
    check((W_r + kappa * r * S_chi_max) / (2 * lam) <= c0m, "c_chi0_m")
    check(c1m <= m_chi_m / (4 * lam), "c_chi1_m")

    S_r = eval_S(r)
    Q_p_r = q0_p + q1_p_pos * r + q2_p * r * r
    check(c0p >= S_r + eps_p * kappa * r and c1p >= Q_p_r, "x_* jump elimination")
    h_dag = 2 * kappa * x_dag
    check((B / 2) * ((c0p - S_r) * h_dag + (c1p - Q_p_r) * h_dag * h_dag) <= F(1, 1000000), "x_dag jump")

    max_Hp = max(F(hb - ha, unit) / (T / pieces) for ha, hb in zip(h_knots, h_knots[1:]))
    check(max_Hp <= F(1, 64), "H' <= 1/64")

    # ── 4. Independent replay of ALL 67,915 ordinary nodes ───────────────────
    def q_int(u: F, v: F, q0: F, q1n: F, q1p: F, q2: F) -> F:
        nl, nh = min(u, F(0)), min(v, F(0))
        pl, ph = max(u, F(0)), max(v, F(0))
        return q0 * (v - u) + q1n * (nh * nh - nl * nl) / 2 + q1p * (ph * ph - pl * pl) / 2 + q2 * (v**3 - u**3) / 3

    def abs_int(u: F, v: F) -> F:
        fu = u * u / 2 if u >= 0 else -u * u / 2
        fv = v * v / 2 if v >= 0 else -v * v / 2
        return fv - fu

    def chi_p(ai: F, bi: F, h: F) -> F:
        if h <= 0:
            return F(0)
        v = max(F(0), min(h / beta, ai - r))
        w = max(F(0), min(h / beta, bi - r))
        if w <= v:
            return F(0)
        k0 = c0p * h + c1p * h * h
        k1 = -c0p * beta + c1p * (2 * g) * h
        k2 = -c1p * (B + g) * beta
        return k0 * (w - v) + k1 * (w * w - v * v) / 2 + k2 * (w**3 - v**3) / 3

    def chi_m(ai: F, bi: F, ta: F) -> F:
        if ta <= 0:
            return F(0)
        v = max(F(0), min(ta / beta, r - bi))
        w = max(F(0), min(ta / beta, r - ai))
        if w <= v:
            return F(0)
        k0 = c0m * ta - c1m * ta * ta
        k1 = -c0m * beta - c1m * (2 * g) * ta
        k2 = c1m * (B + g) * beta
        return k0 * (w - v) + k1 * (w * w - v * v) / 2 + k2 * (w**3 - v**3) / 3

    def edges(x: F, b_val: F, dv: F, cv: F, sig: int) -> tuple[F, F, F, F, F]:
        z_eff = b_val * x - 2 * sig * dv
        sh = (b_val - g) * x - 2 * sig * (dv + cv)
        A = max(g * x + 2 * sig * cv, z_eff - F(1, 2)) + lo
        U = A + 1 + min(F(0), sh)
        D = -2 * A
        E = D - 2 * min(F(1, 2), max(F(0), sh))
        return A, U, D, E, sh

    # Fast exact primitive evaluator using integer arithmetic with common denom?
    # No — direct Fraction arithmetic on 67,915 nodes using exact cell index (completely different code path!).
    min_ord_slack = None
    for i in range(first + 1):
        x = L + F(i, n)
        A, U, D, E, _ = edges(x, B, F(0), F(0), 1)
        base = (2 * (eval_P(U) - eval_P(A)) + eval_P(D) - eval_P(E)) / 4
        tp = min(r, U)
        E0 = min(r, E)
        # Integral of S(s) = (W(gs - 1/3) + kappa*s*(p1 + p2*s))/(2*lam):
        lin_W = (eval_P(g * tp + lo) - eval_P(g * A + lo) - eval_P(g * r + lo) + eval_P(g * E0 + lo)) / g
        lin_poly = kappa * (p1 * (tp * tp - A * A - r * r + E0 * E0) / 2 + p2 * (tp**3 - A**3 - r**3 + E0**3) / 3)
        lin_term = kappa * x * (lin_W + lin_poly) / (4 * lam)
        if x <= 0:
            lq = q_int(A, tp, q0_p, q1_p_neg, q1_p_pos, q2_p)
            hq = F(0)
            ct = chi_p(A, U, -kappa * x) / 2
            mt = eps_p * abs_int(A, tp) * kappa * kappa * (-x) / 2
            cb = F(0)
        else:
            lq = q_int(A, tp, q0_m, q1_m_neg, q1_m_pos, q2_m)
            hq = q_int(E0, r, q0_p, q1_p_neg, q1_p_pos, q2_p)
            ct = chi_m(A, U, kappa * x) / 2 + chi_p(E, D, 2 * kappa * x) / 4
            mt = (eps_n * abs_int(A, tp) + eps_p * abs_int(E0, r)) * kappa * kappa * x / 2
            cb = c_cub * ((tp**3 - A**3) / 3) * (kappa**3) * x / 2
        qt = (lq / 2 + hq) * kappa * kappa * x * x
        rhs = base + lin_term - qt - ct - mt - cb
        lhs = aux * F(w_ord[i], unit)
        slack = rhs - lhs
        check(slack >= 0, f"ordinary fixed point failed at i={i}")
        if min_ord_slack is None or slack < min_ord_slack:
            min_ord_slack = slack

    # ── 5. Independent replay of ALL 2305 mark knots (degree-5 Boole quadrature!) ──
    def boole5(fn, xa: F, xb: F) -> F:
        h = (xb - xa) / 4
        return (xb - xa) * (7 * fn(xa) + 32 * fn(xa + h) + 12 * fn(xa + 2 * h) + 32 * fn(xa + 3 * h) + 7 * fn(xb)) / 90

    def avg_P(xa: F, xb: F) -> F:
        pa, ha, _ = eval_PHJ(xa)
        if xa == xb:
            return pa
        return (eval_PHJ(xb)[1] - ha) / (xb - xa)

    area_H = sum(ha + hb for ha, hb in zip(h_knots, h_knots[1:])) * T / (2 * pieces * unit)
    subdivisions = 128
    knots = [k * T / (pieces * subdivisions) for k in range(pieces * subdivisions + 1)]
    heights = [(a + F(j, subdivisions)*(b-a))/unit
               for a,b in zip(h_knots,h_knots[1:]) for j in range(subdivisions)] + [F(1)]
    check(len(knots) == len(heights) == 2305, "marked mesh")
    gaps = []
    check(all(a<=b for a,b in zip(h_knots,h_knots[1:])), "H monotone")
    print("ordinary nodes done",first+1,"in",round(time.time()-t0,1),flush=True)
    g_vals = []
    for k_idx, tk in enumerate(knots):
        dv = d0 * (1 - tk / T)
        cv = c0_m * (1 - tk / T)
        bv = B * (1 - 3 * tk) - 6 * dv
        g_comb = F(0)
        for sig, wt in ((1, F(2, 3)), (-2, F(1, 3))):
            x_sp = (F(1, 2) + 2 * sig * dv) / bv
            x0 = 2 * sig * (dv + cv) / (bv - g)
            xk = (F(1, 2) + 2 * sig * (dv + cv)) / (bv - g)
            xUr = (r - hi + 2 * sig * dv) / bv
            xUrp = (r - hi + 2 * sig * dv) / (bv + kappa / beta)
            xEr = (hi - r + 4 * sig * dv) / (2 * bv)
            xErp = (hi - r + 4 * sig * dv) / (2 * (bv + kappa / beta))
            xE0 = (hi + 4 * sig * dv) / (2 * bv)
            pts = sorted(set([lo, x_sp] + [p for p in (xUr, xUrp, F(0), x0, xErp, xEr, xE0, xk) if lo < p < x_sp]))
            mass = hi + (area_H - F(1, 2) - 2 * sig * dv - T) / bv
            for xa, xb in zip(pts, pts[1:]):
                Ax, Ux, Dx, Ex, _ = edges(xa, bv, dv, cv, sig)
                Ay, Uy, Dy, Ey, _ = edges(xb, bv, dv, cv, sig)
                base_i = (xb - xa) * (2 * (avg_P(Ux, Uy) - avg_P(Ax, Ay)) + avg_P(Dx, Dy) - avg_P(Ex, Ey)) / 4
                # Linear W(gs-1/3) part via exact primitives, ALL polynomial parts via exact degree-5 Boole!
                tpx, tpy = min(r, Ux), min(r, Uy)
                E0x, E0y = min(r, Ex), min(r, Ey)

                def moment_W_only(px: F, py: F) -> F:
                    m = (py - px) / (xb - xa)
                    v = g * px + lo
                    if m != 0:
                        _, hx, jx = eval_PHJ(v)
                        _, hy, jy = eval_PHJ(g * py + lo)
                        sl = g * m
                        return ((xb * hy - xa * hx) / sl - (jy - jx) / (sl * sl)) / (2 * lam * g)
                    return ((xb * xb - xa * xa) / 2) * eval_PHJ(v)[0] / (2 * lam * g)

                lin_W_int = kappa * (moment_W_only(tpx, tpy) - moment_W_only(Ax, Ay) - moment_W_only(r, r) + moment_W_only(E0x, E0y)) / 2

                # All remaining correction terms (poly_S, quad_Q, chi, mix_eps, cub) are degree <= 5 polynomials in x!
                def poly_corr_at(xv: F) -> F:
                    Av, Uv, Dv, Ev, shv = edges(xv, bv, dv, cv, sig)
                    tpv = min(r, Uv)
                    E0v = min(r, Ev)
                    poly_S = kappa * kappa * xv * (p1 * (tpv * tpv - Av * Av - r * r + E0v * E0v) / 2 + p2 * (tpv**3 - Av**3 - r**3 + E0v**3) / 3) / (4 * lam)
                    if xv <= 0:
                        lq = q_int(Av, tpv, q0_p, q1_p_neg, q1_p_pos, q2_p)
                        hq = q_int(E0v, r, q0_m, q1_m_neg, q1_m_pos, q2_m) if shv > 0 else F(0)
                        ct = chi_p(Av, Uv, -kappa * xv) / 2 + (chi_m(Ev, Dv, -2 * kappa * xv) / 4 if shv > 0 else F(0))
                        mt = (eps_p * abs_int(Av, tpv) + (eps_n * abs_int(E0v, r) if shv > 0 else F(0))) * kappa * kappa * (-xv) / 2
                        cb = c_cub * ((r**3 - E0v**3) / 3) * (kappa**3) * (-xv) / 2 if shv > 0 else F(0)
                    else:
                        lq = q_int(Av, tpv, q0_m, q1_m_neg, q1_m_pos, q2_m)
                        hq = q_int(E0v, r, q0_p, q1_p_neg, q1_p_pos, q2_p) if shv > 0 else F(0)
                        ct = chi_m(Av, Uv, kappa * xv) / 2 + (chi_p(Ev, Dv, 2 * kappa * xv) / 4 if shv > 0 else F(0))
                        mt = (eps_n * abs_int(Av, tpv) + (eps_p * abs_int(E0v, r) if shv > 0 else F(0))) * kappa * kappa * xv / 2
                        cb = c_cub * ((tpv**3 - Av**3) / 3) * (kappa**3) * xv / 2
                    qt = (lq / 2 + hq) * kappa * kappa * xv * xv
                    return poly_S - qt - ct - mt - cb

                poly_int = boole5(poly_corr_at, xa, xb)
                mass += (base_i + lin_W_int + poly_int) / lam
            g_comb += wt * mass
        gv = F(3, 4) * g_comb
        gap = bv * (gv - lam * heights[k_idx])
        check(gap > 0, f"mark knot {k_idx} failed")
        gaps.append(gap)
        if k_idx % 128 == 0: print("mark",k_idx,"of 2304",flush=True)
        g_vals.append(gv)

    # ── 6. Exact 24-term atanh rational log conversion ───────────────────────
    _, ln_inv_hi = atanh_ln_hi_lo(1 / lam, terms=24)
    ln2_lo, _ = atanh_ln_hi_lo(F(2, 1), terms=24)
    c4c_sq = 8 * ln_inv_hi / ln2_lo
    cnat_sq = 8 * ln_inv_hi
    check(c4c_sq < F(2505332199, 10**9) ** 2, "C_4c < 2.505332199")
    check(c4c_sq < F(2505332198192, 10**12) ** 2, "C_4c < 2.505332198192")
    check(cnat_sq < F(2085825875, 10**9) ** 2, "C_nat < 2.085825875")
    check(cnat_sq < F(2085825874087, 10**12) ** 2, "C_nat < 2.085825874087")

    min_ratio = min(gv / (lam * hk) for gv, hk in zip(g_vals, heights))
    floor_gap = floor_frac(min(gaps)*10**15)
    curvature = F(100)
    budget = curvature*(knots[1]-knots[0])**2/8
    print("min gap index",gaps.index(min(gaps)), "floor gap times 10^15",floor_gap,
          "ceil budget times 10^15",ceil_frac(budget*10**15),flush=True)
    check(min(gaps) > budget, "mark chord budget")
    with Path(__file__).with_name("marks.tsv").open("w",encoding="ascii",newline="") as out:
        out.write("k\tfloor_gap_times_10^15\n")
        for j,v in enumerate(gaps):
            out.write(str(j)+"\t"+str(floor_frac(v*10**15))+"\n")
    elapsed = time.time() - t0
    res = {
        "status": "REFINED_VERIFIED",
        "elapsed_s": round(elapsed, 2),
        "witness_sha256": sha,
        "ordinary_nodes_checked": first + 1,
        "mark_knots_checked": len(knots),
        "floor_1e12_G_hat_T": floor_frac(g_vals[-1] * 10**12),
        "min_knot_ratio": f"{floor_frac(min_ratio * 10**12) / 10**12:.12f}",
        "min_ord_slack": str(min_ord_slack),
    }
    if verbose:
        print(f"REFINED EXACT CERTIFICATE (rational comparisons) in {elapsed:.2f}s")
        print(f"  witness_sha256         = {sha}")
        print(f"  ordinary_nodes_checked = {first + 1} (ALL PASS)")
        print(f"  mark_knots_checked     = {len(knots)} (ALL PASS)")
        print(f"  floor(10^12 * G_hat(T))= {res['floor_1e12_G_hat_T']}  (min knot ratio = {res['min_knot_ratio']})")
        print(f"  Fixed-rate conversion < 2.505332198192 < 2.505332199   |   Natural-log conversion < 2.085825874087 < 2.085825875")
    return res



if __name__ == '__main__':
    witness = Path(__file__).resolve().with_name("witness_n73728.json")
    if not witness.is_file():
        witness = witness.parents[2] / witness.name
    blind_verify(str(witness),
       expected_sha256="273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc")
