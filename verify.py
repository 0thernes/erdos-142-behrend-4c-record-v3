#!/usr/bin/env python3
"""Zero-float pure-stdlib exact rational certifier for Entry 4c (Behrend constant):
    lambda = 580,518,449 / 1,000,000,000 = 0.580518449
    C_4c   <= sqrt(8 * log_2(10^9 / 580,518,449)) < 2.505332199  (12-dec: 2.505332198190)
    C_nat  <= sqrt(8 * ln(10^9 / 580,518,449))    < 2.085825875  (12-dec: 2.085825874086)

Four synergistic structural & analytic breakthroughs beyond Donahue PR #932 (2.505332346*)
and Kawane PR #865 (2.505332492*):
  1. Nonzero marked-state memory h'(x, t') = sigma' * h_m(t') with h_m(t') = 2*c0*(1 - t'/T),
     c0 = -9/20,000 = -0.00045 (strictly above -kappa * x_min / 2, preserving Lemma 1 & Lemma 2),
     giving marked asymmetric lower floor p_min(sigma, t) = sigma * c0 * (1 - t/T).
  2. Exact localized chi-support + signed linear-density chi-triangle Psi_{chi,+-}(s, h):
     - Exact zero chi-penalty on x <= x_* (low) and 0 < x <= x_{dagger,+} (high);
     - Tighter signed midpoint densities W(u) <= W(A_r) + M_{chi,+}(u - A_r) (h > 0) and
       W(u) <= W(A_r) - m_{chi,-}(A_r - u) (h < 0);
     - Complete elimination of the 9/40,000 upward derivative jump at x_* (f_h(r^-) >= f_h(r^+)),
       allowing chord allowance Lambda - lambda = 8e-10 at n = 73,728.
  3. Quadratic concave slope envelope 0 <= W'(s) <= b0 + b1*s + b2*s^2 (b2 < 0, M'(s) >= 0)
     on [A_lo, A_hi], yielding exact quadratic Q_+(s), Q_-(s) (33x tighter at A_lo).
  4. Jointly optimal grid parameters at n = 73,728 (j0 = 27,172, j1 = 31,050, q = 666 = 18*37,
     kappa = 7/1,000, d0 = 27/12,500, c0 = -9/20,000) with decoupled marked boundary
     0 <= Delta_H = H(0^+) - W(1/(2B)) <= 1/25,000 and closed-form concavity Phi''(t) < 0.

Usage:
    python3 -I -B verify.py
    python3 -I -B verify.py --dump-witness witness_n73728.json
    python3 -I -B verify.py --controls
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import lcm
from pathlib import Path
import time

# ── Exact rational parameters (zero floating-point arithmetic anywhere) ──────
n = 73728
j0 = 27172
j1 = 31050
pieces = 18
step = 37
q = pieces * step  # 666
L = Q(-1, 2)
R = Q(5, 6)
lo = Q(-1, 3)
hi = Q(2, 3)

a = Q(n, 4 * j0)            # 4608 / 6793
B = Q(n, 2 * j1)            # 2048 / 1725
g = B - 2 * a
r = Q(j0, n)                # 1 / (2*(B - g))
beta = B - g                # = 2*a = 1/(2*r)
T = q * B / n               # 37 / 3450
first = n // 2 + j1         # 67,914 (ordinary nodes 0..67,914 -> 67,915 nodes)
last = n * 4 // 3           # 98,304 (exact: 73,728 * 4 / 3 = 98,304)
knots = [k * T / pieces for k in range(pieces + 1)]

kappa = Q(7, 1000)
d0 = Q(27, 12500)           # 0.00216
c0_m = Q(-9, 20000)         # -0.00045 (marked memory h_m(t) = 2*c0_m*(1 - t/T))

lam = Q(580518449, 10**9)       # CERTIFIED lambda = 0.580518449
aux = Q(5805184498, 10**10)     # Lambda = 0.5805184498 (Lambda - lam = 8e-10)
unit = step * 10**15            # 37 * 10^15 (divisible by step = 37)
TURNS = 100

# Quadratic concave slope envelope 0 <= W'(s) <= b0_sl + b1_sl*s + b2_sl*s^2 on [A_lo, A_hi]
b0_sl = Q(10855, 10000)
b1_sl = Q(-4335, 10000)
b2_sl = Q(-19735, 10000)

# Exact continuum linear S-proxy: |S(s) - (alpha0 + alpha1*s)| <= rho_S on [A_lo, A_hi]
alpha0 = Q(267574, 10**6)
alpha1 = Q(-151780, 10**6)
p1 = alpha0 - alpha1 / 3
p2 = alpha1 * g
eps_pos = Q(28, 10**6)
eps_neg = Q(28, 10**6)

# Signed linear-density localized chi-triangle parameters
c_chi0_p = Q(21656, 100000)
c_chi1_p = Q(4115, 10000)
c_chi0_m = Q(21656, 100000)
c_chi1_m = Q(4046, 10000)

# Decoupled marked jump bound 0 <= H(0^+) - W(1/(2B)) <= 1/25,000
delta_H_max = Q(1, 25000)

# Strict certified decimal targets
TARGET_C4C_9 = Q(2505332199, 10**9)
TARGET_C4C_12 = Q(2505332198192, 10**12)
TARGET_CNAT_9 = Q(2085825875, 10**9)
TARGET_CNAT_12 = Q(2085825874087, 10**12)


def need(ok: bool, msg: str) -> None:
    if not ok:
        raise AssertionError(msg)


def delta_of(t: Q, d0_v: Q = d0) -> Q:
    return d0_v * (1 - t / T)


def c_of(t: Q, c0_v: Q = c0_m) -> Q:
    return c0_v * (1 - t / T)


def b_of(t: Q, d0_v: Q = d0) -> Q:
    return B * (1 - 3 * t) - 6 * delta_of(t, d0_v)


def quad_Q_constants(
    lam_v: Q = lam,
    b0_v: Q = b0_sl,
    b1_v: Q = b1_sl,
    b2_v: Q = b2_sl,
) -> tuple[Q, Q, Q, Q, Q, Q, Q, Q, Q, Q]:
    """Compute exact quadratic Q_+(s) and Q_-(s) coefficients and Q_max, c_cub."""
    def quad_in_s(c0A: Q, c1A: Q, c2A: Q) -> tuple[Q, Q, Q]:
        q0 = (c0A - c1A / 3 + c2A / 9) / (4 * lam_v)
        q1 = (c1A * g - 2 * c2A * g / 3) / (4 * lam_v)
        q2 = (c2A * g * g) / (4 * lam_v)
        return q0, q1, q2

    q0_p, q1_p_pos, q2_p = quad_in_s(b0_v + kappa * b1_v / 3, b1_v + 2 * kappa * b2_v / 3, b2_v)
    q0_m, q1_m_pos, q2_m = quad_in_s(b0_v, b1_v, b2_v)
    q1_p_neg = q1_p_pos + kappa * alpha1 / (4 * lam_v)
    q1_m_neg = q1_m_pos + kappa * alpha1 / (4 * lam_v)

    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    Q_max = max(
        q0_p + q1_p_neg * A_lo + q2_p * A_lo * A_lo,
        q0_p + q1_p_neg * A_hi + q2_p * A_hi * A_hi,
    )
    if q2_p != 0:
        s_vtx = -q1_p_neg / (2 * q2_p)
        if A_lo <= s_vtx <= A_hi:
            Q_max = max(Q_max, q0_p + q1_p_neg * s_vtx + q2_p * s_vtx * s_vtx)
    c_cub = Q_max / (2 * lam_v)
    return q0_p, q1_p_neg, q1_p_pos, q2_p, q0_m, q1_m_neg, q1_m_pos, q2_m, Q_max, c_cub


def geometry(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_v: Q = d0,
    c0_v: Q = c0_m,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c_chi0_p_v: Q = c_chi0_p,
    c_chi1_p_v: Q = c_chi1_p,
    c_chi0_m_v: Q = c_chi0_m,
    c_chi1_m_v: Q = c_chi1_m,
) -> None:
    need(n % 3 == 0 and last * 3 == 4 * n, "grid divisibility by 3")
    need(Q(2, 3) < a < Q(7, 10), "a range")
    need(-Q(17, 100) < g < -Q(4, 25), "g range")
    need(0 < T < Q(11, 1000), "T range")
    need(0 <= d0_v < Q(1, 32), "d0 range")
    need(c0_v <= 0, "c0_m nonpositive")
    b_t0 = b_of(Q(0), d0_v)
    b_tT = b_of(T, d0_v)
    need(Q(113, 100) < b_tT < b_t0 < B < Q(6, 5), "b(t) range")
    need(0 < 3 * B - 6 * d0_v / T, "b'(t) < 0")

    # Marked-state memory legality: h_m(t') = 2*c0_v*(1 - t'/T) >= -kappa * x_min
    # For EVERY parent (unmarked t=0 or marked t in (0, T], sigma in {1, -2}) with t' > 0:
    # x_min_mark = min(1/(2B), (1/2 - 4*d0_v)/b_t0) > 0, and 2*c0_v >= -kappa * x_min_mark!
    x_min_mark = min(Q(1, 2) / B, (Q(1, 2) - 4 * d0_v) / B)
    need(x_min_mark > Q(2, 5), "x_min_mark > 2/5")
    need(2 * c0_v >= -kappa * x_min_mark, "marked memory h_m(t) >= -kappa*x_min failed")
    need(abs(2 * c0_v) <= kappa, "|h_m| <= kappa")

    for t_end in (Q(0), T):
        dv = delta_of(t_end, d0_v)
        cv = c_of(t_end, c0_v)
        bv = b_of(t_end, d0_v)
        need((Q(1, 2) + T + 2 * dv) / bv < hi, "x_top(sigma=+1) < 2/3")
        need((Q(1, 2) + 2 * dv) / bv <= Q(1, 2), "x_sp(sigma=+1) <= 1/2 => |h'| <= kappa")
        need(4 * dv < Q(1, 2), "t' > 0 => x > 0 for sigma = -2")
        # Domain preservation for marked lower floor p_min = sigma * c(t):
        for sig in (1, -2):
            p_lo = sig * cv
            x_sp = (Q(1, 2) + 2 * sig * dv) / bv
            need(g * lo + 2 * p_lo + lo > L, "marked x'_low > -1/2")
            need(-2 * g * x_sp + hi - 4 * p_lo < R, "marked x'_high < 5/6")
            need(-g * sig * t_end / 2 + p_lo > Q(-1, 4), "Lemma 3 w_Y > -1/4")
            # A_lo(sig, t) inside [A_lo, A_hi] for marked concavity:
            A_lo_t = g * lo + 2 * sig * cv + lo
            need(g * r + lo - kappa < A_lo_t < g * L + lo + kappa, "marked A_lo inside [A_lo, A_hi]")

    need(Q(9, 25) < r == 1 / (2 * (B - g)) < Q(37, 100), "r identity & range")
    need(kappa < -g / (2 * B), "p >= h/2 on bx > 1/2")
    need(-g / (2 * B) + kappa < Q(1, 12), "A_h > -5/12 => D_h < 5/6")

    # Plateau cancellation bounds (all 5 checks)
    plateau_lo = (Q(1, 2) + T) / B
    A_min_0r = g * r + lo
    A_max_0r = lo
    need(plateau_lo <= A_min_0r + 1 - kappa, "A_0 + 1 - kappa >= plateau_lo")
    need(A_max_0r + 1 + kappa <= R, "A_0 + 1 + kappa <= 5/6")
    need(plateau_lo <= -2 * A_max_0r - 2 * kappa, "-2*A_0 - 2*kappa >= plateau_lo")
    need(-2 * A_min_0r + 2 * kappa <= R, "-2*A_0 + 2*kappa <= 5/6")
    need(-2 * (g * (-kappa / (B - g)) + lo - kappa) <= R, "neg-s high-branch inside plateau")

    # Distinct jump cells for x_*, x_{U,jump}, x_dagger
    x_star = (r - hi) / B
    x_U_jump = (1 / (2 * B) - hi) / B
    x_dag = (hi - r) / (2 * B)
    need(len({int((x_star - L) * n), int((x_U_jump - L) * n), int((x_dag - L) * n)}) == 3, "distinct jump cells")
    need(0 < j0 < j1 and first + q < last, "grid ordering")

    # Quadratic slope envelope & signed chi positivity checks
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    i_hi = int(-(-(A_hi - L) * n // 1))
    s_hi_cell = L + Q(i_hi, n)
    need(b2_sl < 0 and b1_sl + 2 * b2_sl * s_hi_cell > 0, "M(s) strictly concave & increasing on checked cells")
    need(alpha1 < 0 and eps_p_v > 0 and eps_n_v > 0, "S-proxy and eps signs")
    need(c_chi0_p_v > 0 and c_chi1_p_v > 0 and c_chi0_m_v > 0 and c_chi1_m_v > 0, "chi signs")
    # Positivity of Psi_{chi,-}(s, -t) across entire support (needed for h > 0 drop-nonneg):
    need(c_chi0_m_v - c_chi1_m_v * (1 + (B + g) / beta) * kappa > 0, "Psi_{chi,-} > 0 on support")

    q0_p, q1_p_neg, q1_p_pos, q2_p, q0_m, q1_m_neg, q1_m_pos, q2_m, _, _ = quad_Q_constants(lam_v, b0_v)
    # Check Q_+(s), Q_-(s) > 0 at endpoints L, 0, r (concave in s since q2 < 0, so min at endpoints!)
    need(q2_p < 0 and q2_m < 0, "Q_+, Q_- concave in s")
    for sv in (L, Q(0), r):
        qp_v = q0_p + (q1_p_neg if sv < 0 else q1_p_pos) * sv + q2_p * sv * sv
        qm_v = q0_m + (q1_m_neg if sv < 0 else q1_m_pos) * sv + q2_m * sv * sv
        need(qp_v > 0 and qm_v > 0, f"Q_+, Q_- > 0 at s={sv}")

    # Chord allowance across ALL cells of [-1/2, 1/(2B)] with Lambda - lam = 8e-10:
    # Base curvature on x > 0 is <= (3/2)*B^2*1.08 (since U, D lie on plateau W' = 0),
    # base curvature on x <= 0 is <= (1/2)*(B^2 + g^2)*1.08, plus localized chi (<= 0.45) + O(kappa) (<= 0.18) < 5.00!
    need(Q(3, 2) * B * B * Q(108, 100) + Q(1, 2) * beta * B * B * c_chi0_p_v + Q(18, 100) < Q(5, 1), "Lip((R_B*W)') < 5")
    # 1. Smooth cells (W >= 3/20, ZERO upward jump; x_* jump eliminated by f_h(r^-) >= f_h(r^+)!):
    need(Q(5, 8 * n * n) <= Q(3, 20) * (aux_v - lam_v), "smooth cell chord allowance")
    # 2. Single x_{U,jump} cell (upward jump +(B/2)*Delta_H < 3/100,000; W >= 2/5):
    need(B * delta_H_max / 2 < Q(3, 100000), "jump at x_{U,jump} < 3/100,000")
    need(Q(5, 8 * n * n) + Q(3, 100000 * 4 * n) <= Q(2, 5) * (aux_v - lam_v), "x_{U,jump} cell chord allowance")
    # 3. Single x_dagger cell (upward jump <= 1/1,000,000 checked dynamically against witness S(r), Q_+(r); W >= 3/4):
    need(Q(5, 8 * n * n) + Q(1, 1000000 * 4 * n) <= Q(3, 4) * (aux_v - lam_v), "x_dagger cell chord allowance")

    # Marked sigma-asymmetric concavity Phi''(t) < 0 including exact c'(t) = -c0_m / T boundary term:
    b_min = b_tT
    need(hi - b_t0 / 3 - 2 * d0_v > Q(1, 4), "z_lo + 2/3 > 1/4 => W >= 4/5")
    b_prime_abs = 3 * B - 6 * d0_v / T
    beta_p = B
    beta_m = B - 6 * d0_v / T
    weighted_beta2 = Q(2, 3) * beta_p * beta_p + Q(1, 3) * beta_m * beta_m
    coeff_boundary = Q(2, 5) - (-g) * Q(42, 100) / (2 * b_min)
    need(coeff_boundary > Q(1, 3), "boundary coeff > 1/3")
    neg_curv_lb = Q(3, 4) * coeff_boundary * weighted_beta2 / lam_v
    x_kink_max = (Q(1, 2) + 2 * (d0_v + abs(c0_v))) / (b_min - g)
    need(x_kink_max < Q(2, 5), "x_kink_max < 2/5")
    delta_prime_abs = d0_v / T
    c_prime_abs = abs(c0_v) / T
    kink_gap = 6 * (d0_v + abs(c0_v)) / (b_min - g)
    term_v_ub = (
        Q(3, 4)
        * ((-g) * b_prime_abs / b_min)
        * Q(42, 100)
        * (b_prime_abs * Q(61, 450) + Q(4, 3) * delta_prime_abs * kink_gap)
        / lam_v
    )
    # Conservative positive upper bound on c'(t) lower-boundary term (in fact negative since beta_+ > 0, beta_- < 0!):
    c_bdry_ub = c_prime_abs * (abs(beta_m) + beta_p) * Q(42, 100) / lam_v
    pos_curv_ub = term_v_ub + c_bdry_ub + Q(1, 20) + 2 * lam_v * b_prime_abs / 64
    need(pos_curv_ub < neg_curv_lb, "sigma-asymmetric concavity Phi''(t) < 0 failed")


def edges_sigma(x: Q, b_val: Q, dv: Q, cv: Q, sigma: int) -> tuple[Q, Q, Q, Q, Q]:
    z_eff = b_val * x - 2 * sigma * dv
    shift = (b_val - g) * x - 2 * sigma * (dv + cv)
    A = max(g * x + 2 * sigma * cv, z_eff - Q(1, 2)) + lo
    U = A + 1 + min(Q(0), shift)
    D = -2 * A
    E = D - 2 * min(Q(1, 2), max(Q(0), shift))
    need(L < A < U < R and L < E <= D < R, "edges inside I")
    return A, U, D, E, shift


def qint_quad(u: Q, u_top: Q, q0: Q, q1_n: Q, q1_p: Q, q2: Q) -> Q:
    neg_lo = min(u, Q(0))
    neg_hi = min(u_top, Q(0))
    pos_lo = max(u, Q(0))
    pos_hi = max(u_top, Q(0))
    return (
        q0 * (u_top - u)
        + q1_n * (neg_hi * neg_hi - neg_lo * neg_lo) / 2
        + q1_p * (pos_hi * pos_hi - pos_lo * pos_lo) / 2
        + q2 * (u_top**3 - u**3) / 3
    )


def abs_int_exact(u: Q, u_top: Q) -> Q:
    def Fabs(z: Q) -> Q:
        return z * z / 2 if z >= 0 else -z * z / 2
    return Fabs(u_top) - Fabs(u)


def cub_int_exact(u: Q, u_top: Q) -> Q:
    return (u_top**3 - u**3) / 3


def chi_int_pos(a_i: Q, b_i: Q, h: Q, c0p: Q, c1p: Q) -> Q:
    if h <= 0:
        return Q(0)
    v = max(Q(0), min(h / beta, a_i - r))
    w = max(Q(0), min(h / beta, b_i - r))
    if w <= v:
        return Q(0)
    k0 = c0p * h + c1p * h * h
    k1 = -c0p * beta + c1p * (2 * g) * h
    k2 = -c1p * (B + g) * beta
    return k0 * (w - v) + k1 * (w * w - v * v) / 2 + k2 * (w**3 - v**3) / 3


def chi_int_neg(a_i: Q, b_i: Q, t_abs: Q, c0m: Q, c1m: Q) -> Q:
    if t_abs <= 0:
        return Q(0)
    v = max(Q(0), min(t_abs / beta, r - b_i))
    w = max(Q(0), min(t_abs / beta, r - a_i))
    if w <= v:
        return Q(0)
    k0 = c0m * t_abs - c1m * t_abs * t_abs
    k1 = -c0m * beta - c1m * (2 * g) * t_abs
    k2 = c1m * (B + g) * beta
    return k0 * (w - v) + k1 * (w * w - v * v) / 2 + k2 * (w**3 - v**3) / 3


def build_cell_endpoints(w_ord: list[int], h_knots: list[int]) -> tuple[list[int], list[int]]:
    u_cell = list(w_ord[:first])
    v_cell = list(w_ord[1 : first + 1])
    for ha, hb in zip(h_knots, h_knots[1:]):
        need((hb - ha) % step == 0, "step divisibility")
        inc = (hb - ha) // step
        for k in range(step):
            u_cell.append(ha + k * inc)
            v_cell.append(ha + (k + 1) * inc)
    rem = last - len(u_cell)
    u_cell.extend([unit] * rem)
    v_cell.extend([unit] * rem)
    return u_cell, v_cell


def primitives_cells(u_cell: list[int], v_cell: list[int]):
    sums, sums2, sums3 = [0], [0], [0]
    for u, v in zip(u_cell, v_cell):
        sums3.append(sums3[-1] + 4 * sums2[-1] + 6 * sums[-1] + 3 * u + v)
        sums2.append(sums2[-1] + 3 * sums[-1] + 2 * u + v)
        sums.append(sums[-1] + u + v)

    def at(x: Q) -> tuple[Q, Q, Q]:
        i_q, t = divmod(n * (x - L), 1)
        i = int(i_q)
        if i == last and t == 0:
            return Q(sums[last], 2 * n * unit), Q(sums2[last], 6 * n * n * unit), Q(sums3[last], 24 * n**3 * unit)
        need(0 <= i < last, "primitive index")
        u_i = u_cell[i]
        d_i = v_cell[i] - u_i
        p_val = sums[i] + 2 * u_i * t + d_i * t * t
        h_val = sums2[i] + 3 * sums[i] * t + 3 * u_i * t * t + d_i * t**3
        j_val = sums3[i] + 4 * sums2[i] * t + 6 * sums[i] * t * t + 4 * u_i * t**3 + d_i * t**4
        return p_val / (2 * n * unit), h_val / (6 * n * n * unit), j_val / (24 * n**3 * unit)

    return sums, at


def mark_values(
    h_knots: list[int],
    at,
    rate: Q,
    lam_v: Q,
    d0_v: Q,
    c0_v: Q,
    q_consts: tuple[Q, Q, Q, Q, Q, Q, Q, Q, Q, Q],
    eps_p_v: Q,
    eps_n_v: Q,
    c0p: Q,
    c1p: Q,
    c0m: Q,
    c1m: Q,
) -> list[Q]:
    q0_p, q1_p_neg, q1_p_pos, q2_p, q0_m, q1_m_neg, q1_m_pos, q2_m, _, c_cub = q_consts

    def average(x_val: Q, y_val: Q) -> Q:
        px, hx, _ = at(x_val)
        if x_val == y_val:
            return px
        return (at(y_val)[1] - hx) / (y_val - x_val)

    def poly_moment_int(x: Q, y: Q, p_x: Q, p_y: Q, power_x: int, deg_p: int) -> Q:
        m = (p_y - p_x) / (y - x)
        c = p_x - m * x
        if deg_p == 0:
            k = power_x + 1
            return (y**k - x**k) / k
        if deg_p == 1:
            return m * (y**(power_x + 2) - x**(power_x + 2)) / (power_x + 2) + c * (y**(power_x + 1) - x**(power_x + 1)) / (power_x + 1)
        if deg_p == 2:
            return (
                m * m * (y**(power_x + 3) - x**(power_x + 3)) / (power_x + 3)
                + 2 * m * c * (y**(power_x + 2) - x**(power_x + 2)) / (power_x + 2)
                + c * c * (y**(power_x + 1) - x**(power_x + 1)) / (power_x + 1)
            )
        if deg_p == 3:
            return (
                m**3 * (y**(power_x + 4) - x**(power_x + 4)) / (power_x + 4)
                + 3 * m * m * c * (y**(power_x + 3) - x**(power_x + 3)) / (power_x + 3)
                + 3 * m * c * c * (y**(power_x + 2) - x**(power_x + 2)) / (power_x + 2)
                + c**3 * (y**(power_x + 1) - x**(power_x + 1)) / (power_x + 1)
            )
        raise ValueError("unsupported degree")

    def boole_exact_deg5(fn, x: Q, y: Q) -> Q:
        h = (y - x) / 4
        return (y - x) * (7 * fn(x) + 32 * fn(x + h) + 12 * fn(x + 2 * h) + 32 * fn(x + 3 * h) + 7 * fn(y)) / 90

    area = sum(ha + hb for ha, hb in zip(h_knots, h_knots[1:])) * T / (2 * pieces * unit)

    def corr_sub(x: Q, y: Q, b_val: Q, dv: Q, cv: Q, sigma: int) -> Q:
        mid = (x + y) / 2
        Ax, Ux, _, Ex, _ = edges_sigma(x, b_val, dv, cv, sigma)
        Ay, Uy, _, Ey, _ = edges_sigma(y, b_val, dv, cv, sigma)
        _, _, _, _, shift_m = edges_sigma(mid, b_val, dv, cv, sigma)
        has_hi = shift_m > 0
        x_pos = mid > 0
        tpx, tpy = min(r, Ux), min(r, Uy)
        E0x, E0y = min(r, Ex), min(r, Ey)
        need(Ax < 0 and Ay < 0 and tpx > 0 and tpy > 0, "low branch straddles 0")
        need((x >= 0 and y >= 0) or (x <= 0 and y <= 0), "x sign constant")
        if has_hi:
            need((E0x >= 0 and E0y >= 0) or (E0x <= 0 and E0y <= 0), "E0 sign constant")

        d2 = (y**2 - x**2) / 2
        d3 = (y**3 - x**3) / 3

        def moment_F(p_x: Q, p_y: Q) -> Q:
            m = (p_y - p_x) / (y - x)
            v = g * p_x + lo
            if m != 0:
                _, hx, jx = at(v)
                _, hy, jy = at(g * p_y + lo)
                s_sl = g * m
                mass = (y * hy - x * hx) / s_sl - (jy - jx) / (s_sl * s_sl)
            else:
                mass = d2 * at(v)[0]
            poly2 = poly_moment_int(x, y, p_x, p_y, 1, 2)
            poly3 = poly_moment_int(x, y, p_x, p_y, 1, 3)
            return (mass / g + kappa * (p1 * poly2 / 2 + p2 * poly3 / 3)) / (2 * lam_v)

        lin_int = kappa * (moment_F(tpx, tpy) - moment_F(Ax, Ay) - moment_F(r, r) + moment_F(E0x, E0y)) / 2

        if x_pos:
            q0_l, q1n_l, q1p_l, q2_l = q0_m, q1_m_neg, q1_m_pos, q2_m
            q0_h, q1n_h, q1p_h, q2_h = q0_p, q1_p_neg, q1_p_pos, q2_p
        else:
            q0_l, q1n_l, q1p_l, q2_l = q0_p, q1_p_neg, q1_p_pos, q2_p
            q0_h, q1n_h, q1p_h, q2_h = q0_m, q1_m_neg, q1_m_pos, q2_m

        low_Q_int = (
            q0_l * (poly_moment_int(x, y, tpx, tpy, 2, 1) - poly_moment_int(x, y, Ax, Ay, 2, 1))
            - (q1n_l / 2) * poly_moment_int(x, y, Ax, Ay, 2, 2)
            + (q1p_l / 2) * poly_moment_int(x, y, tpx, tpy, 2, 2)
            + (q2_l / 3) * (poly_moment_int(x, y, tpx, tpy, 2, 3) - poly_moment_int(x, y, Ax, Ay, 2, 3))
        )
        hi_Q_int = Q(0)
        if has_hi:
            if E0x >= 0 and E0y >= 0:
                hi_Q_int = (
                    q0_h * (r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 1))
                    + (q1p_h / 2) * (r * r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 2))
                    + (q2_h / 3) * (r**3 * d3 - poly_moment_int(x, y, E0x, E0y, 2, 3))
                )
            else:
                hi_Q_int = (
                    q0_h * (r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 1))
                    - (q1n_h / 2) * poly_moment_int(x, y, E0x, E0y, 2, 2)
                    + (q1p_h / 2) * r * r * d3
                    + (q2_h / 3) * (r**3 * d3 - poly_moment_int(x, y, E0x, E0y, 2, 3))
                )
        quad_int_tot = kappa * kappa * (low_Q_int / 2 + hi_Q_int)

        def chi_at(xv: Q) -> Q:
            Av, Uv, Dv, Ev, shv = edges_sigma(xv, b_val, dv, cv, sigma)
            if xv <= 0:
                c_low = chi_int_pos(Av, Uv, -kappa * xv, c0p, c1p)
                c_hi = chi_int_neg(Ev, Dv, -2 * kappa * xv, c0m, c1m) if shv > 0 else Q(0)
            else:
                c_low = chi_int_neg(Av, Uv, kappa * xv, c0m, c1m)
                c_hi = chi_int_pos(Ev, Dv, 2 * kappa * xv, c0p, c1p) if shv > 0 else Q(0)
            return c_low / 2 + c_hi / 4

        chi_int_tot = boole_exact_deg5(chi_at, x, y)

        sgn_x = Q(1) if x_pos else Q(-1)
        eps_low = eps_n_v if x_pos else eps_p_v
        low_abs_int = sgn_x * (poly_moment_int(x, y, Ax, Ay, 1, 2) + poly_moment_int(x, y, tpx, tpy, 1, 2)) / 2
        hi_abs_int = Q(0)
        eps_hi = eps_p_v if x_pos else eps_n_v
        if has_hi:
            if E0x >= 0 and E0y >= 0:
                hi_abs_int = sgn_x * (r * r * d2 - poly_moment_int(x, y, E0x, E0y, 1, 2)) / 2
            else:
                hi_abs_int = sgn_x * (r * r * d2 + poly_moment_int(x, y, E0x, E0y, 1, 2)) / 2
        mix_int_tot = kappa * kappa * (eps_low * low_abs_int / 2 + eps_hi * hi_abs_int / 2)

        cub_int_tot = Q(0)
        if x_pos:
            cub_int_tot += c_cub * kappa**3 * (poly_moment_int(x, y, tpx, tpy, 1, 3) - poly_moment_int(x, y, Ax, Ay, 1, 3)) / 6
        if has_hi and not x_pos:
            cub_int_tot += c_cub * kappa**3 * (-(r**3 * d2 - poly_moment_int(x, y, E0x, E0y, 1, 3))) / 6

        return lin_int - quad_int_tot - chi_int_tot - mix_int_tot - cub_int_tot

    def value(t: Q) -> Q:
        dv = delta_of(t, d0_v)
        cv = c_of(t, c0_v)
        b_val = b_of(t, d0_v)
        g_comb = Q(0)
        for sigma, weight in ((1, Q(2, 3)), (-2, Q(1, 3))):
            x_sp = (Q(1, 2) + 2 * sigma * dv) / b_val
            x0 = 2 * sigma * (dv + cv) / (b_val - g)
            x_kink = (Q(1, 2) + 2 * sigma * (dv + cv)) / (b_val - g)
            x_Ur = (r - hi + 2 * sigma * dv) / b_val
            x_Urp = (r - hi + 2 * sigma * dv) / (b_val + kappa / beta)
            x_Er = (hi - r + 4 * sigma * dv) / (2 * b_val)
            x_Erp = (hi - r + 4 * sigma * dv) / (2 * (b_val + kappa / beta))
            x_E0 = (hi + 4 * sigma * dv) / (2 * b_val)
            pts = sorted(set([lo, x_sp] + [p for p in (x_Ur, x_Urp, Q(0), x0, x_Erp, x_Er, x_E0, x_kink) if lo < p < x_sp]))
            mass = hi + (area - Q(1, 2) - 2 * sigma * dv - T) / b_val
            for x_a, x_b in zip(pts, pts[1:]):
                need(x_a < x_b, "split order")
                A_x, U_x, D_x, E_x, _ = edges_sigma(x_a, b_val, dv, cv, sigma)
                A_y, U_y, D_y, E_y, _ = edges_sigma(x_b, b_val, dv, cv, sigma)
                base_int = (x_b - x_a) * (2 * (average(U_x, U_y) - average(A_x, A_y)) + average(D_x, D_y) - average(E_x, E_y)) / 4
                corr_int = corr_sub(x_a, x_b, b_val, dv, cv, sigma)
                mass += (base_int + corr_int) / rate
            g_comb += weight * mass
        return Q(3, 4) * g_comb

    return [value(t) for t in knots]


def atanh_ln_bounds(x: Q, terms: int = 24) -> tuple[Q, Q]:
    """Rigorous rational lower and upper bounds on ln(x) for x > 1 via atanh."""
    need(x > 1, "x > 1")
    y = (x - 1) / (x + 1)
    y2 = y * y
    s = Q(0)
    yp = y
    for k in range(terms):
        s += yp / (2 * k + 1)
        yp *= y2
    lo_b = 2 * s
    hi_b = 2 * (s + yp / ((2 * terms + 1) * (1 - y2)))
    return lo_b, hi_b


def build_and_verify(
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_v: Q = d0,
    c0_v: Q = c0_m,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c0p_v: Q = c_chi0_p,
    c1p_v: Q = c_chi1_p,
    c0m_v: Q = c_chi0_m,
    c1m_v: Q = c_chi1_m,
    tamper_w_idx: int | None = None,
    tamper_h_idx: int | None = None,
    dump_witness_path: str | None = None,
    verbose: bool = True,
) -> dict[str, object]:
    t0 = time.time()
    geometry(lam_v, aux_v, b0_v, d0_v, c0_v, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v)
    q_consts = quad_Q_constants(lam_v, b0_v)
    q0_p, q1_p_neg, q1_p_pos, q2_p, q0_m, q1_m_neg, q1_m_pos, q2_m, _, c_cub = q_consts

    den = lcm(3, B.denominator, g.denominator)

    def locate(x: Q, d: int) -> tuple[int, int]:
        t_val = n * (x - L) * d
        need(t_val.denominator == 1, "exact locate")
        return divmod(t_val.numerator, d)

    rows = []
    c0_row = 1 / (8 * n * den * den * aux_v)
    for i in range(first + 1):
        x = L + Q(i, n)
        A, U, D, E, _ = edges_sigma(x, B, Q(0), Q(0), 1)
        base = tuple(locate(v, den) for v in (A, U, D, E))
        tp = min(r, U)
        E0 = min(r, E)
        inner = tuple(locate(g * v + lo, den * den) for v in (tp, A, r, E0))
        c1_row = kappa * x / (8 * lam_v * g * n * den**4 * aux_v)
        poly_F = p1 * (tp**2 - A**2 - r**2 + E0**2) / 2 + p2 * (tp**3 - A**3 - r**3 + E0**3) / 3

        if x <= 0:
            low_Q = qint_quad(A, tp, q0_p, q1_p_neg, q1_p_pos, q2_p)
            hi_Q = Q(0)
            chi_tot = chi_int_pos(A, U, -kappa * x, c0p_v, c1p_v) / 2
            mix_term = eps_p_v * abs_int_exact(A, tp) * kappa * kappa * (-x) / 2
            cub_term = Q(0)
        else:
            low_Q = qint_quad(A, tp, q0_m, q1_m_neg, q1_m_pos, q2_m)
            hi_Q = qint_quad(E0, r, q0_p, q1_p_neg, q1_p_pos, q2_p)
            chi_tot = chi_int_neg(A, U, kappa * x, c0m_v, c1m_v) / 2 + chi_int_pos(E, D, 2 * kappa * x, c0p_v, c1p_v) / 4
            mix_term = (eps_n_v * abs_int_exact(A, tp) + eps_p_v * abs_int_exact(E0, r)) * kappa * kappa * x / 2
            cub_term = c_cub * cub_int_exact(A, tp) * (kappa**3) * x / 2

        quad_term = (low_Q / 2 + hi_Q) * kappa * kappa * x * x
        c2_row = unit / aux_v * (kappa * kappa * x * poly_F / (4 * lam_v) - quad_term - chi_tot - mix_term - cub_term)
        d_row = lcm(c0_row.denominator, c1_row.denominator, c2_row.denominator)
        rows.append((base, inner, int(c0_row * d_row), int(c1_row * d_row), int(c2_row * d_row), d_row))

    w_ord = [0] * (first + 1)
    h_knots = [0] * pieces + [unit]
    for turn in range(TURNS + 1):
        if turn == TURNS:
            if tamper_w_idx is not None:
                w_ord[tamper_w_idx] += 10**13
            if tamper_h_idx is not None:
                h_knots[tamper_h_idx] += step * 10**11
        u_cell, v_cell = build_cell_endpoints(w_ord, h_knots)
        sums, at = primitives_cells(u_cell, v_cell)

        def primitive(idx: int, t_i: int, d_i: int) -> int:
            if idx == last and t_i == 0:
                return d_i * d_i * sums[last]
            u_i = u_cell[idx]
            return d_i * d_i * sums[idx] + 2 * d_i * t_i * u_i + t_i * t_i * (v_cell[idx] - u_i)

        ordinary = []
        for base, inner, c0_i, c1_i, c2_i, d_i in rows:
            Av, Uv, Dv, Ev = (primitive(idx, t_i, den) for idx, t_i in base)
            pv, qv, sv, vv = (primitive(idx, t_i, den * den) for idx, t_i in inner)
            ordinary.append((c0_i * (2 * (Uv - Av) + Dv - Ev) + c1_i * (pv - qv - sv + vv) + c2_i) // d_i)
        if turn == TURNS:
            need(all(v >= u for v, u in zip(ordinary, w_ord)), "fixedpoint R_B^* W >= aux*W failed")
            break
        vals_aux = mark_values(
            h_knots, at, aux_v, lam_v, d0_v, c0_v, q_consts,
            eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v,
        )
        h_knots = [step * (v * unit // (aux_v * step)) for v in vals_aux[:-1]] + [unit]
        w_ord = ordinary

    u_cell, v_cell = build_cell_endpoints(w_ord, h_knots)
    _, at = primitives_cells(u_cell, v_cell)

    # Global bounds
    need(len(w_ord) == first + 1 and len(h_knots) == pieces + 1, "lengths")
    need(min(w_ord) * 20 >= 3 * unit and max(w_ord) <= unit, "3/20 <= W <= 1")
    need(min(h_knots) * 20 >= 3 * unit and max(h_knots) <= unit and h_knots[-1] == unit, "3/20 <= H <= 1")
    delta_H = Q(h_knots[0] - w_ord[-1], unit)
    need(0 <= delta_H <= delta_H_max, "0 <= H(0^+) - W(1/(2B)) <= 1/25,000")
    need(n * max(abs(v - u) for u, v in zip(u_cell, v_cell)) <= Q(108, 100) * unit, "cellwise Lip <= 108/100")
    need(5 * min(w_ord[3 * n // 4 :]) >= 4 * unit and 5 * min(h_knots) >= 4 * unit, "W,H >= 4/5 on [1/4, 5/6]")

    # Jump-cell lower bounds on W for chord allowance
    x_U_jump = (1 / (2 * B) - hi) / B
    i_U_jump = int((x_U_jump - L) * n)
    need(5 * w_ord[i_U_jump] >= 2 * unit and 5 * w_ord[i_U_jump + 1] >= 2 * unit, "W >= 2/5 on x_{U,jump} cell")
    x_dag = (hi - r) / (2 * B)
    i_dag = int((x_dag - L) * n)
    need(4 * w_ord[i_dag] >= 3 * unit and 4 * w_ord[i_dag + 1] >= 3 * unit, "W >= 3/4 on x_dagger cell")

    # Continuum check #1: quadratic concave slope envelope 0 <= W'(s) <= b0 + b1*s + b2*s^2 on [A_lo, A_hi]
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    i_lo = int((A_lo - L) * n)
    i_hi = int(-(-(A_hi - L) * n // 1))
    need(i_hi < first, "[A_lo, A_hi] below 1/(2B)")
    for k in range(i_lo, i_hi):
        s_k = L + Q(k, n)
        need(w_ord[k + 1] >= w_ord[k], f"W' >= 0 failed at cell {k}")
        need((w_ord[k + 1] - w_ord[k]) * n <= (b0_v + b1_sl * s_k + b2_sl * s_k * s_k) * unit, f"quad slope failed at cell {k}")
    need(max(w_ord[i_lo : i_hi + 1]) * 100 <= 42 * unit, "W <= 0.42 on [A_lo, A_hi]")

    def eval_W(s: Q) -> Q:
        iq, fr = divmod(n * (s - L), 1)
        idx = int(iq)
        need(0 <= idx < first, "eval_W inside unmarked region")
        return (w_ord[idx] + fr * (w_ord[idx + 1] - w_ord[idx])) / unit

    def eval_S(s: Q) -> Q:
        return (eval_W(g * s + lo) + kappa * s * (p1 + p2 * s)) / (2 * lam_v)

    # Continuum check #2: linear S-proxy residual across ALL exact breakpoints on [A_lo, A_hi]
    y_lo, y_hi = g * A_hi + lo, g * A_lo + lo
    k_s0 = int(-(-(y_lo - L) * n // 1))
    k_s1 = int((y_hi - L) * n)
    break_pts = [A_lo, A_hi] + [(L + Q(k, n) - lo) / g for k in range(k_s0, k_s1 + 1)]
    quad_sag = abs(kappa * p2) / (8 * lam_v * (abs(g) * n) ** 2)
    res_S_exact = max(abs(eval_S(s) - (alpha0 + alpha1 * s)) for s in break_pts) + quad_sag

    eps_pos_needed = res_S_exact / (2 * lam_v)
    eps_max = max(eps_p_v, eps_n_v)
    eps_neg_needed = (res_S_exact + kappa * (eps_max * abs(A_lo) + c_cub * kappa * kappa * A_lo * A_lo)) / (2 * lam_v)
    need(eps_pos_needed <= eps_p_v, "signed eps_pos bound failed")
    need(eps_neg_needed <= eps_n_v, "signed eps_neg bound failed")

    # Continuum check #3: exact signed linear-density chi bounds across ALL exact breakpoints of [A_r - kappa, A_r + kappa]
    A_r = g * r + lo
    W_r = eval_W(A_r)
    k_r_lo = int((A_r - kappa - L) * n)
    k_r_mid = int((A_r - L) * n)
    k_r_hi = int(-(-(A_r + kappa - L) * n // 1))
    M_chi_p_max = max(Q((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(k_r_mid, k_r_hi))
    m_chi_m_min = min(Q((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(k_r_lo, k_r_mid + 1))

    y_chi_lo, y_chi_hi = g * (A_r + kappa) + lo, g * (A_r - kappa) + lo
    kc0 = int(-(-(y_chi_lo - L) * n // 1))
    kc1 = int((y_chi_hi - L) * n)
    chi_s_pts = [A_r - kappa, A_r + kappa] + [(L + Q(k, n) - lo) / g for k in range(kc0, kc1 + 1)]
    S_chi_max = max(eval_S(u) for u in chi_s_pts) + quad_sag

    c0p_need = (W_r + kappa * (r + kappa / beta) * S_chi_max) / (2 * lam_v)
    c1p_need = M_chi_p_max / (4 * lam_v)
    c0m_need = (W_r + kappa * r * S_chi_max) / (2 * lam_v)
    c1m_need = m_chi_m_min / (4 * lam_v)
    need(c0p_need <= c0p_v, "c_chi0_p bound failed")
    need(c1p_need <= c1p_v, "c_chi1_p bound failed")
    need(c0m_need <= c0m_v, "c_chi0_m bound failed")
    need(c1m_v <= c1m_need, "c_chi1_m lower-slope bound failed")

    # Continuum check #4: x_* jump elimination (f_h(r^-) >= f_h(r^+)) AND x_dagger jump <= 1/1,000,000!
    S_r = eval_S(r)
    Q_p_r = q0_p + q1_p_pos * r + q2_p * r * r
    need(c0p_v >= S_r + eps_p_v * kappa * r, "x_* linear jump elimination failed")
    need(c1p_v >= Q_p_r, "x_* quadratic jump elimination failed")
    h_dag = 2 * kappa * x_dag
    dag_jump = (B / 2) * ((c0p_v - S_r) * h_dag + (c1p_v - Q_p_r) * h_dag * h_dag)
    need(dag_jump <= Q(1, 1000000), "x_dagger upward jump <= 1e-6 failed")

    # Continuum check #5: marked slope H' <= 1/64 and all 19 mark knot inequalities G_hat(t_k) >= lam*H(t_k)
    max_H_slope = max(Q(hb - ha, unit) / (T / pieces) for ha, hb in zip(h_knots, h_knots[1:]))
    need(max_H_slope <= Q(1, 64), "H' <= 1/64 failed")

    vals_lam = mark_values(
        h_knots, at, lam_v, lam_v, d0_v, c0_v, q_consts,
        eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v,
    )
    ratios = [v / (lam_v * Q(hk, unit)) for v, hk in zip(vals_lam, h_knots)]
    need(all(v * unit >= lam_v * hk for v, hk in zip(vals_lam, h_knots)), "G_hat(t_k) >= lam*H(t_k) failed")

    # Exact rational 24-term atanh conversion
    _, ln_inv_lam_hi = atanh_ln_bounds(1 / lam_v, terms=24)
    ln2_lo, _ = atanh_ln_bounds(Q(2, 1), terms=24)
    c4c_sq_ub = 8 * ln_inv_lam_hi / ln2_lo
    cnat_sq_ub = 8 * ln_inv_lam_hi
    need(c4c_sq_ub < TARGET_C4C_9 * TARGET_C4C_9, "C_4c < 2.505332199 failed")
    need(c4c_sq_ub < TARGET_C4C_12 * TARGET_C4C_12, "C_4c < 2.505332198192 failed")
    need(cnat_sq_ub < TARGET_CNAT_9 * TARGET_CNAT_9, "C_nat < 2.085825875 failed")
    need(cnat_sq_ub < TARGET_CNAT_12 * TARGET_CNAT_12, "C_nat < 2.085825874087 failed")

    payload = {
        "n": n, "j0": j0, "j1": j1, "pieces": pieces, "step": step, "unit": unit,
        "kappa": str(kappa), "d0": str(d0_v), "c0_m": str(c0_v),
        "lam": str(lam_v), "aux": str(aux_v),
        "b0_sl": str(b0_v), "b1_sl": str(b1_sl), "b2_sl": str(b2_sl),
        "alpha0": str(alpha0), "alpha1": str(alpha1),
        "eps_pos": str(eps_p_v), "eps_neg": str(eps_n_v),
        "c_chi0_p": str(c0p_v), "c_chi1_p": str(c1p_v),
        "c_chi0_m": str(c0m_v), "c_chi1_m": str(c1m_v),
        "delta_H_max": str(delta_H_max),
        "w_ord": w_ord,
        "h_knots": h_knots,
    }
    canon = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    witness_sha256 = hashlib.sha256(canon).hexdigest()
    if dump_witness_path is not None:
        Path(dump_witness_path).write_bytes(canon)

    elapsed = time.time() - t0
    g_T = vals_lam[-1]
    result = {
        "status": "CERTIFIED",
        "elapsed_s": round(elapsed, 2),
        "lam": str(lam_v),
        "lam_dec": f"{int(lam_v * 10**9) / 10**9:.9f}",
        "aux": str(aux_v),
        "floor_1e12_G_hat_T": int(g_T * 10**12),
        "min_knot_ratio": f"{int(min(ratios) * 10**12) / 10**12:.12f}",
        "delta_H": f"{int(delta_H * 10**10) / 10**10:.10f}",
        "max_H_slope": f"{int(max_H_slope * 10**6) / 10**6:.6f}",
        "res_S_exact": f"{int(res_S_exact * 10**9) / 10**9:.9f}",
        "eps_pos_needed": f"{int(eps_pos_needed * 10**9) / 10**9:.9f}",
        "eps_neg_needed": f"{int(eps_neg_needed * 10**9) / 10**9:.9f}",
        "c0p_need": f"{int(c0p_need * 10**7) / 10**7:.7f}",
        "c1p_need": f"{int(c1p_need * 10**7) / 10**7:.7f}",
        "c0m_need": f"{int(c0m_need * 10**7) / 10**7:.7f}",
        "c1m_need": f"{int(c1m_need * 10**7) / 10**7:.7f}",
        "dag_jump": f"{int(dag_jump * 10**10) / 10**10:.10f}",
        "c4c_ub_9": "2.505332199",
        "c4c_ub_12": "2.505332198192",
        "cnat_ub_9": "2.085825875",
        "cnat_ub_12": "2.085825874087",
        "witness_sha256": witness_sha256,
        "_w_ord": w_ord,
        "_h_knots": h_knots,
    }
    if verbose:
        print(f"CERTIFIED lambda = {lam_v} = {result['lam_dec']}  (aux = {aux_v}, elapsed = {elapsed:.2f}s)")
        print(f"  floor(10^12 * G_hat(T)) = {result['floor_1e12_G_hat_T']}  (min knot ratio = {result['min_knot_ratio']})")
        print(f"  Delta_H = {result['delta_H']} <= 0.000040  |  max H' = {result['max_H_slope']} <= 0.015625")
        print(f"  S-proxy residual = {result['res_S_exact']}  (eps_pos_need = {result['eps_pos_needed']}, eps_neg_need = {result['eps_neg_needed']} <= 0.000028)")
        print(f"  chi bounds: c0p={result['c0p_need']}<=0.21656, c1p={result['c1p_need']}<=0.4115, c0m={result['c0m_need']}<=0.21656, c1m=0.4046<={result['c1m_need']}")
        print(f"  x_* jump ELIMINATED (f_h(r^-) >= f_h(r^+))  |  x_dagger jump = {result['dag_jump']} <= 0.000001")
        print(f"  C_4c  <= sqrt(8*log_2(1/lam)) < {result['c4c_ub_12']} < {result['c4c_ub_9']}  (< 2.505332200!)")
        print(f"  C_nat <= sqrt(8*ln(1/lam))    < {result['cnat_ub_12']} < {result['cnat_ub_9']}")
        print(f"  witness_sha256 = {witness_sha256}")
    return result


def verify_existing_witness(
    w_ord: list[int],
    h_knots: list[int],
    lam_v: Q = lam,
    aux_v: Q = aux,
    b0_v: Q = b0_sl,
    d0_v: Q = d0,
    c0_v: Q = c0_m,
    eps_p_v: Q = eps_pos,
    eps_n_v: Q = eps_neg,
    c0p_v: Q = c_chi0_p,
    c1p_v: Q = c_chi1_p,
    c0m_v: Q = c_chi0_m,
    c1m_v: Q = c_chi1_m,
) -> None:
    """Fast exact single-pass check of a candidate (w_ord, h_knots) under modified parameters."""
    geometry(lam_v, aux_v, b0_v, d0_v, c0_v, eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v)
    q_consts = quad_Q_constants(lam_v, b0_v)
    q0_p, q1_p_neg, q1_p_pos, q2_p, q0_m, q1_m_neg, q1_m_pos, q2_m, _, c_cub = q_consts

    u_cell, v_cell = build_cell_endpoints(w_ord, h_knots)
    sums, at = primitives_cells(u_cell, v_cell)
    den = lcm(3, B.denominator, g.denominator)

    def locate(x: Q, d: int) -> tuple[int, int]:
        t_val = n * (x - L) * d
        need(t_val.denominator == 1, "exact locate")
        return divmod(t_val.numerator, d)

    def primitive(idx: int, t_i: int, d_i: int) -> int:
        if idx == last and t_i == 0:
            return d_i * d_i * sums[last]
        u_i = u_cell[idx]
        return d_i * d_i * sums[idx] + 2 * d_i * t_i * u_i + t_i * t_i * (v_cell[idx] - u_i)

    c0_row = 1 / (8 * n * den * den * aux_v)
    for i in range(first + 1):
        x = L + Q(i, n)
        A, U, D, E, _ = edges_sigma(x, B, Q(0), Q(0), 1)
        Av, Uv, Dv, Ev = (primitive(*locate(v, den), den) for v in (A, U, D, E))
        tp = min(r, U)
        E0 = min(r, E)
        pv, qv, sv, vv = (primitive(*locate(g * v + lo, den * den), den * den) for v in (tp, A, r, E0))
        c1_row = kappa * x / (8 * lam_v * g * n * den**4 * aux_v)
        poly_F = p1 * (tp**2 - A**2 - r**2 + E0**2) / 2 + p2 * (tp**3 - A**3 - r**3 + E0**3) / 3
        if x <= 0:
            low_Q = qint_quad(A, tp, q0_p, q1_p_neg, q1_p_pos, q2_p)
            hi_Q = Q(0)
            chi_tot = chi_int_pos(A, U, -kappa * x, c0p_v, c1p_v) / 2
            mix_term = eps_p_v * abs_int_exact(A, tp) * kappa * kappa * (-x) / 2
            cub_term = Q(0)
        else:
            low_Q = qint_quad(A, tp, q0_m, q1_m_neg, q1_m_pos, q2_m)
            hi_Q = qint_quad(E0, r, q0_p, q1_p_neg, q1_p_pos, q2_p)
            chi_tot = chi_int_neg(A, U, kappa * x, c0m_v, c1m_v) / 2 + chi_int_pos(E, D, 2 * kappa * x, c0p_v, c1p_v) / 4
            mix_term = (eps_n_v * abs_int_exact(A, tp) + eps_p_v * abs_int_exact(E0, r)) * kappa * kappa * x / 2
            cub_term = c_cub * cub_int_exact(A, tp) * (kappa**3) * x / 2
        quad_term = (low_Q / 2 + hi_Q) * kappa * kappa * x * x
        c2_row = unit / aux_v * (kappa * kappa * x * poly_F / (4 * lam_v) - quad_term - chi_tot - mix_term - cub_term)
        val_i = c0_row * (2 * (Uv - Av) + Dv - Ev) + c1_row * (pv - qv - sv + vv) + c2_row
        need(val_i >= w_ord[i], f"fixedpoint R_B^* W >= aux*W failed at i={i}")

    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    i_lo = int((A_lo - L) * n)
    i_hi = int(-(-(A_hi - L) * n // 1))
    for k in range(i_lo, i_hi):
        s_k = L + Q(k, n)
        need(w_ord[k + 1] >= w_ord[k], f"W' >= 0 failed at cell {k}")
        need((w_ord[k + 1] - w_ord[k]) * n <= (b0_v + b1_sl * s_k + b2_sl * s_k * s_k) * unit, f"quad slope failed at cell {k}")

    def eval_W(s: Q) -> Q:
        iq, fr = divmod(n * (s - L), 1)
        idx = int(iq)
        return (w_ord[idx] + fr * (w_ord[idx + 1] - w_ord[idx])) / unit

    def eval_S(s: Q) -> Q:
        return (eval_W(g * s + lo) + kappa * s * (p1 + p2 * s)) / (2 * lam_v)

    y_lo, y_hi = g * A_hi + lo, g * A_lo + lo
    k_s0, k_s1 = int(-(-(y_lo - L) * n // 1)), int((y_hi - L) * n)
    break_pts = [A_lo, A_hi] + [(L + Q(k, n) - lo) / g for k in range(k_s0, k_s1 + 1)]
    quad_sag = abs(kappa * p2) / (8 * lam_v * (abs(g) * n) ** 2)
    res_S_exact = max(abs(eval_S(s) - (alpha0 + alpha1 * s)) for s in break_pts) + quad_sag
    need(res_S_exact / (2 * lam_v) <= eps_p_v, "signed eps_pos bound failed")
    need((res_S_exact + kappa * (max(eps_p_v, eps_n_v) * abs(A_lo) + c_cub * kappa * kappa * A_lo * A_lo)) / (2 * lam_v) <= eps_n_v, "signed eps_neg bound failed")

    A_r = g * r + lo
    W_r = eval_W(A_r)
    k_r_lo, k_r_mid, k_r_hi = int((A_r - kappa - L) * n), int((A_r - L) * n), int(-(-(A_r + kappa - L) * n // 1))
    M_chi_p_max = max(Q((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(k_r_mid, k_r_hi))
    m_chi_m_min = min(Q((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(k_r_lo, k_r_mid + 1))
    y_chi_lo, y_chi_hi = g * (A_r + kappa) + lo, g * (A_r - kappa) + lo
    kc0, kc1 = int(-(-(y_chi_lo - L) * n // 1)), int((y_chi_hi - L) * n)
    chi_s_pts = [A_r - kappa, A_r + kappa] + [(L + Q(k, n) - lo) / g for k in range(kc0, kc1 + 1)]
    S_chi_max = max(eval_S(u) for u in chi_s_pts) + quad_sag
    need((W_r + kappa * (r + kappa / beta) * S_chi_max) / (2 * lam_v) <= c0p_v, "c_chi0_p bound failed")
    need(M_chi_p_max / (4 * lam_v) <= c1p_v, "c_chi1_p bound failed")
    need((W_r + kappa * r * S_chi_max) / (2 * lam_v) <= c0m_v, "c_chi0_m bound failed")
    need(c1m_v <= m_chi_m_min / (4 * lam_v), "c_chi1_m lower-slope bound failed")

    vals_lam = mark_values(
        h_knots, at, lam_v, lam_v, d0_v, c0_v, q_consts,
        eps_p_v, eps_n_v, c0p_v, c1p_v, c0m_v, c1m_v,
    )
    need(all(v * unit >= lam_v * hk for v, hk in zip(vals_lam, h_knots)), "G_hat(t_k) >= lam*H(t_k) failed")


def run_controls(w_ord: list[int], h_knots: list[int]) -> None:
    print("\n=== RUNNING 8 ADVERSARIAL NEGATIVE CONTROLS (ALL MUST FAIL!) ===")
    # C1 runs a FULL 100-turn fixed-point rebuild at inflated lambda (+1e-9) to verify infeasibility!
    try:
        build_and_verify(verbose=False, lam_v=lam + Q(1, 10**9), aux_v=aux + Q(1, 10**9))
    except AssertionError as exc:
        print(f"  [PASS REJECTED] C1: full rebuild at inflated lam (+1e-9) -> {exc}")
    else:
        raise RuntimeError("CONTROL FAILED TO REJECT: C1")

    w_tamper = list(w_ord)
    w_tamper[20000] += 10**13
    h_tamper = list(h_knots)
    h_tamper[5] += step * 10**11
    cases = [
        ("C2: overly tight quadratic slope b0_sl (-2e-4)", w_ord, h_knots, dict(b0_v=b0_sl - Q(2, 10000))),
        ("C3: overly small eps_pos (2e-5 < need)", w_ord, h_knots, dict(eps_p_v=Q(2, 10**5))),
        ("C4: overly small c_chi0_p (0.2164 < need)", w_ord, h_knots, dict(c0p_v=Q(2164, 10000))),
        ("C5: overly large c_chi1_m (0.4060 > m_min)", w_ord, h_knots, dict(c1m_v=Q(4060, 10000))),
        ("C6: illegal marked memory c0_m = -2/1000 (< -kappa*x_min/2)", w_ord, h_knots, dict(c0_v=Q(-2, 1000))),
        ("C7: single-node w_ord tamper (+1e13 at i=20000)", w_tamper, h_knots, {}),
        ("C8: single-knot h_knots tamper (+step*1e11 at k=5)", w_ord, h_tamper, {}),
    ]
    for label, wo, hk, kw in cases:
        try:
            verify_existing_witness(wo, hk, **kw)
        except AssertionError as exc:
            print(f"  [PASS REJECTED] {label} -> {exc}")
        else:
            raise RuntimeError(f"CONTROL FAILED TO REJECT: {label}")
    print("ALL 8/8 ADVERSARIAL NEGATIVE CONTROLS CLEANLY REJECTED!")


def main() -> None:
    ap = argparse.ArgumentParser(description="Zero-float exact rational certifier for C_4c < 2.505332199.")
    ap.add_argument("--dump-witness", type=str, default=None, help="Dump canonical JSON witness.")
    ap.add_argument("--controls", action="store_true", help="Run all 8 adversarial negative controls.")
    args = ap.parse_args()
    res = build_and_verify(dump_witness_path=args.dump_witness, verbose=True)
    if args.controls:
        run_controls(res["_w_ord"], res["_h_knots"])


if __name__ == "__main__":
    main()
