module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

@[expose] public section

/-!
# Quadratic Concave Slope Envelope, Signed Linear-Density χ-Bounds & x_*-Jump Elimination

Universal, zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`)
Lean 4.35.0 formalization of our V3 sharp reduction inequalities:
1. **Quadratic Concave `h > 0` Integral Bound (cleared of factor 12):**
   For `M(A + τ) = M0 + M1*τ + b2*τ^2` with `b2 ≤ 0`, `M1 ≥ 0`, `0 ≤ h ≤ κ`:
   `6*M0*h^2 + 2*M1*h^3 + b2*h^4 ≤ (6*M0 + 2*M1*κ)*h^2` (drops `b2*h^4 ≤ 0` and bounds `h^3 ≤ κ*h^2`).
2. **Quadratic Concave `h < 0` Zero-Shift Integral Bound (cleared of factor 12):**
   For `t = -h ≥ 0`, `b2 ≤ 0`, `M1 ≥ 0`:
   `6*M0*t^2 - 2*M1*t^3 + b2*t^4 ≤ 6*M0*t^2` (BOTH `t^3` and `t^4` drop with ZERO shift!).
3. **Signed Linear-Density χ-Triangle Midpoint Bounds (`h > 0` and `h < 0`):**
   Exact midpoint integration identities for `W(u) ≤ W_r + M_{χ,+}(u - A_r)` (`h > 0`) and
   `W(u) ≤ W_r - m_{χ,-}(A_r - u)` (`h < 0`) over `[A_0, A_h]` and `[A - t, A_h]`.
4. **Exact `x_*` Upward-Jump Elimination (`f_h(r^-) ≥ f_h(r^+)`):**
   Whenever `c0p ≥ S_r + eps_term` and `c1p ≥ Q_r` and `0 ≤ h`,
   `S_r*h + Q_r*h^2 + eps_term*h ≤ c0p*h + c1p*h^2`, forcing the derivative jump at `x_*` to be `≤ 0`!
5. **Signed `h > 0` Sign-Drop, Sensitivity-Slope Split, Marked Tail Moments & Plateau Cancellation.**
-/

namespace Behrend4cV3.QuadraticSignedReduction

/-- **Quadratic Concave `h > 0` Integral Bound (cleared of factor 12):**
`6*M0*h^2 + 2*M1*h^3 + b2*h^4 ≤ (6*M0 + 2*M1*κ)*h^2` for `M1 ≥ 0`, `b2 ≤ 0`, `0 ≤ h ≤ κ`. -/
theorem quad_pos_h_integral_bound (M0 M1 b2 h κ : Int)
    (hM1 : 0 ≤ M1) (hb2 : b2 ≤ 0) (hh : 0 ≤ h) (hκ : h ≤ κ) :
    6 * M0 * (h * h) + 2 * M1 * (h * h * h) + b2 * (h * h * h * h) ≤
    (6 * M0 + 2 * M1 * κ) * (h * h) := by
  have hh2 : 0 ≤ h * h := Int.mul_nonneg hh hh
  have hh4 : 0 ≤ h * h * h * h := by
    have e : h * h * h * h = (h * h) * (h * h) := by ac_rfl
    rw [e]; exact Int.mul_nonneg hh2 hh2
  have hb2h4 : b2 * (h * h * h * h) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hb2 hh4
  have hdiff : 0 ≤ 2 * M1 * (κ - h) * (h * h) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hh2
  have hid : (6 * M0 + 2 * M1 * κ) * (h * h) - (6 * M0 * (h * h) + 2 * M1 * (h * h * h)) =
             2 * M1 * (κ - h) * (h * h) := by
    have e1 : (6 * M0 + 2 * M1 * κ) * (h * h) = 6 * M0 * (h * h) + 2 * M1 * κ * (h * h) :=
      Int.add_mul _ _ _
    have e2 : 2 * M1 * (h * h * h) = 2 * M1 * h * (h * h) := by ac_rfl
    have e3 : 2 * M1 * (κ - h) * (h * h) = 2 * M1 * κ * (h * h) - 2 * M1 * h * (h * h) := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [e1, e2, e3]; omega
  omega

/-- **Quadratic Concave `h < 0` Zero-Shift Integral Bound (cleared of factor 12):**
`6*M0*t^2 - 2*M1*t^3 + b2*t^4 ≤ 6*M0*t^2` for `M1 ≥ 0`, `b2 ≤ 0`, `0 ≤ t`. -/
theorem quad_neg_h_integral_bound (M0 M1 b2 t : Int)
    (hM1 : 0 ≤ M1) (hb2 : b2 ≤ 0) (ht : 0 ≤ t) :
    6 * M0 * (t * t) - 2 * M1 * (t * t * t) + b2 * (t * t * t * t) ≤
    6 * M0 * (t * t) := by
  have ht2 : 0 ≤ t * t := Int.mul_nonneg ht ht
  have ht3 : 0 ≤ t * t * t := Int.mul_nonneg ht2 ht
  have ht4 : 0 ≤ t * t * t * t := by
    have e : t * t * t * t = (t * t) * (t * t) := by ac_rfl
    rw [e]; exact Int.mul_nonneg ht2 ht2
  have h1 : 0 ≤ 2 * M1 * (t * t * t) := Int.mul_nonneg (by omega) ht3
  have h2 : b2 * (t * t * t * t) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hb2 ht4
  omega

/-- **Signed Linear-Density χ-Triangle Midpoint Identities (`h > 0` and `h < 0`):**
1. For `h > 0`, `A_0 = A_r + B*Δ`, `A_h = A_r + g*Δ + h`:
   `A_0 + A_h - 2*A_r = h + (B + g)*Δ`.
2. For `h < 0` (`t = -h`), `A_lo = A_r - g*Δ - t`, `A_h = A_r - B*Δ`:
   `2*A_r - (A_lo + A_h) = t + (B + g)*Δ`. -/
theorem signed_chi_midpoint_identities (Ar B g Δ h t : Int) :
    ((Ar + B * Δ) + (Ar + g * Δ + h) - 2 * Ar = h + (B + g) * Δ) ∧
    (2 * Ar - ((Ar - g * Δ - t) + (Ar - B * Δ)) = t + (B + g) * Δ) := by
  have hd : (B + g) * Δ = B * Δ + g * Δ := Int.add_mul B g Δ
  rw [hd]; constructor <;> omega

/-- **Exact `x_*` Upward-Jump Elimination (`f_h(r^-) ≥ f_h(r^+)` for `h ≥ 0`):**
Whenever `S_r + eps_r ≤ c0p` and `Q_r ≤ c1p` and `0 ≤ h`, the subtracted penalty at `r^-`
is bounded above by the localized χ-penalty at `r^+`:
`S_r*h + Q_r*h^2 + eps_r*h ≤ c0p*h + c1p*h^2`, eliminating the upward jump at `x_*`! -/
theorem x_star_jump_elimination (Sr Qr epsr c0p c1p h : Int)
    (h0 : Sr + epsr ≤ c0p) (h1 : Qr ≤ c1p) (hh : 0 ≤ h) :
    Sr * h + Qr * (h * h) + epsr * h ≤ c0p * h + c1p * (h * h) := by
  have hh2 : 0 ≤ h * h := Int.mul_nonneg hh hh
  have d0 : 0 ≤ (c0p - Sr - epsr) * h := Int.mul_nonneg (by omega) hh
  have d1 : 0 ≤ (c1p - Qr) * (h * h) := Int.mul_nonneg (by omega) hh2
  have e0 : (c0p - Sr - epsr) * h = c0p * h - Sr * h - epsr * h := by
    rw [Int.sub_mul, Int.sub_mul]
  have e1 : (c1p - Qr) * (h * h) = c1p * (h * h) - Qr * (h * h) := Int.sub_mul c1p Qr (h * h)
  omega

/-- **Signed `h > 0` Nonnegativity Sign-Drop Lemma.** -/
theorem signed_pos_h_drop_nonneg (base qTerm eTerm cTerm : Int)
    (hq : 0 ≤ qTerm) (he : 0 ≤ eTerm) (hc : 0 ≤ cTerm) :
    base - qTerm - eTerm - cTerm ≤ base := by
  omega

/-- **Sensitivity-Slope Sign Split (`s ≥ 0, α₁ ≤ 0`).** -/
theorem sensitivity_slope_nonpos_on_pos_s (κ s α₁ h : Int)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hα : α₁ ≤ 0) :
    κ * s * α₁ * (h * h) ≤ 0 := by
  have hks : 0 ≤ κ * s := Int.mul_nonneg hκ hs
  have hksα : κ * s * α₁ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hks hα
  have hh2 : 0 ≤ h * h := by
    by_cases h0 : 0 ≤ h
    · exact Int.mul_nonneg h0 h0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact Int.mul_nonpos_of_nonpos_of_nonneg hksα hh2

/-- **Marked Tail `(2/3, 1/3)` Exact Linear Cancellation & Positive Second Moment.** -/
theorem marked_tail_asymmetry_moments (δ : Int) :
    (2 * (-(2 * 1 * δ)) + 1 * (-(2 * (-2) * δ)) = 0) ∧
    (2 * ((1 : Int) * 1) + 1 * ((-2 : Int) * (-2)) = 6) := by
  constructor <;> omega

/-- **Plateau Upper-Endpoint Exact Cancellation.** -/
theorem plateau_upper_cancellation (A0 Ah : Int) :
    2 * (Ah - A0) + (-2 * (Ah - A0)) = 0 := by
  omega

/-- **Exact Concavity Lower-Boundary Weighted Curvature Identity.** -/
theorem concavity_weighted_beta_sq_ge (B β_m : Int) :
    2 * (B * B) ≤ 2 * (B * B) + β_m * β_m := by
  have hsq : 0 ≤ β_m * β_m := by
    by_cases h : 0 ≤ β_m
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  omega

end Behrend4cV3.QuadraticSignedReduction

end
