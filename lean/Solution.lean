module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Behrend4cV3.RatMath
public import Behrend4cV3.CarryExclusion
public import Behrend4cV3.QuadraticSignedReduction
public import Behrend4cV3.CertParams

/-!
# Verified Solution (`Solution.lean`) — Zero `sorry`, Zero `native_decide`, Zero `Classical.choice`
-/

@[expose] public section

namespace Solution

open Behrend4cV3.Q
open Behrend4cV3.CarryExclusion
open Behrend4cV3.QuadraticSignedReduction
open Behrend4cV3.CertParams

theorem t1_asymmetric_lemma1_surplus :
    ∀ a B t δ σ x : Int,
      let g := B - 2 * a
      let bt := B * (1 - 3 * t) - 6 * δ
      let z := x + σ * t
      let q2 := -(g * σ * t)
      let u2 := (bt - g) * x - 2 * σ * δ
      2 * a * z - (q2 + u2) = (B * t + 2 * δ) * (σ + 3 * x) :=
  lemma1_asymmetric_surplus_identity

theorem t2_case1_case2_and_marked_memory_safety :
    (∀ B g t δ σ₁ σ₂ σ₃ x₁ x₂ x₃ : Int,
      σ₁ + σ₂ + σ₃ = 0 → x₁ + x₂ + x₃ = 0 →
      (-(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = 0) ∧
      ((B * t + 2 * δ) * (σ₁ + 3 * x₁) + (B * t + 2 * δ) * (σ₂ + 3 * x₂) +
       (B * t + 2 * δ) * (σ₃ + 3 * x₃) = 0)) ∧
    (∀ B t δ x : Int, 0 ≤ B → 0 ≤ t → 0 ≤ δ → 0 ≤ 1 + 3 * x →
      0 ≤ (B * t + 2 * δ) * (1 + 3 * x)) ∧
    (∀ κ x_min x₁ x₂ x₃ hm₁ hm₂ hm₃ h'₁ h'₂ h'₃ : Int,
      0 ≤ κ → x₁ + x₂ + x₃ ≤ 0 →
      (h'₁ = -(κ * x₁) ∨ (h'₁ = hm₁ ∧ x_min ≤ x₁ ∧ -(κ * x_min) ≤ hm₁)) →
      (h'₂ = -(κ * x₂) ∨ (h'₂ = hm₂ ∧ x_min ≤ x₂ ∧ -(κ * x_min) ≤ hm₂)) →
      (h'₃ = -(κ * x₃) ∨ (h'₃ = hm₃ ∧ x_min ≤ x₃ ∧ -(κ * x_min) ≤ hm₃)) →
      (hm₁ + hm₁ + (-2) * hm₁ = 0) ∧ (0 ≤ h'₁ + h'₂ + h'₃)) :=
  ⟨lemma1_asymmetric_case1_sum_zero, lemma1_asymmetric_case2_nonneg, lemma1_lemma2_marked_memory_safety⟩

theorem t3_carry_exclusion_and_height_gap :
    (∀ D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int,
      0 ≤ q₁ + q₂ + q₃ → 0 ≤ p₁ + p₂ + p₃ →
      p₁ < y₁ → p₂ < y₂ → p₃ < y₃ →
      (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D →
      (y₁ + y₂ + y₃ ≤ D) ∧ ¬(D + p₁ < y₁) ∧ ¬(D + p₂ < y₂) ∧ ¬(D + p₃ < y₃)) ∧
    (∀ g κ q p z x yX yZ yY : Int,
      p < yX → p < yZ → yY < p + 9 → yX + yZ = 2 * yY - 12 →
      (p + 6 < yY) ∧ (yX < p + 6) ∧ (yZ < p + 6) ∧
      ((g * z + 2 * (q + yX) - 4) + (g * z + 2 * (q + yZ) - 4) + (-2 * (g * z) + 32 - 4 * (q + yY)) = 0) ∧
      (-(κ * x) + -(κ * x) + 2 * (κ * x) = 0)) ∧
    (∀ wX wY wZ : Int, wX + wZ = 2 * wY + 4 → -1 < wY →
      0 < wX * wX + wZ * wZ - 2 * (wY * wY)) :=
  ⟨lemma1_no_high_branch, lemma2_midpoint_carry, lemma3_height_gap_pos⟩

theorem t4_quadratic_signed_chi_and_xstar_elimination :
    (∀ M0 M1 b2 h κ : Int, 0 ≤ M1 → b2 ≤ 0 → 0 ≤ h → h ≤ κ →
      6 * M0 * (h * h) + 2 * M1 * (h * h * h) + b2 * (h * h * h * h) ≤
      (6 * M0 + 2 * M1 * κ) * (h * h)) ∧
    (∀ M0 M1 b2 t : Int, 0 ≤ M1 → b2 ≤ 0 → 0 ≤ t →
      6 * M0 * (t * t) - 2 * M1 * (t * t * t) + b2 * (t * t * t * t) ≤ 6 * M0 * (t * t)) ∧
    (∀ Ar B g Δ h t : Int,
      ((Ar + B * Δ) + (Ar + g * Δ + h) - 2 * Ar = h + (B + g) * Δ) ∧
      (2 * Ar - ((Ar - g * Δ - t) + (Ar - B * Δ)) = t + (B + g) * Δ)) ∧
    (∀ Sr Qr epsr c0p c1p h : Int, Sr + epsr ≤ c0p → Qr ≤ c1p → 0 ≤ h →
      Sr * h + Qr * (h * h) + epsr * h ≤ c0p * h + c1p * (h * h)) :=
  ⟨quad_pos_h_integral_bound, quad_neg_h_integral_bound, signed_chi_midpoint_identities, x_star_jump_elimination⟩

theorem t5_world_record_beats_all_and_conversion :
    (qKawGhat <q qPR932Lam) ∧ (qPR932Ghat <q qLam) ∧
    (qTargetC4c <q mkQ 25053322 10000000) ∧
    (qTargetC4c <q qPR932C4c) ∧ (qTargetC4c <q qKawC4c) ∧ (qTargetC4c <q qGuC4c) ∧
    (ofNat 8 * lnInvLamUB <q qTargetC4c * qTargetC4c * ln2LB) ∧
    (ofNat 8 * lnInvLamUB <q qTargetCnat * qTargetCnat) := by
  have hb := beats_all_prior_records
  have hc := v3_4c_conversion
  refine ⟨hb.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
          lt_of_ltB (by decide), lt_of_ltB (by decide), hc.1, hc.2⟩

theorem t6_geometry_marked_memory_chord_and_concavity :
    (qB * qInvB ≈ ofNat 1) ∧ (qBeta * qInvBeta ≈ ofNat 1) ∧
    (qT * qInvT ≈ ofNat 1) ∧ (qBtT * qInvBtT ≈ ofNat 1) ∧ ((qBtT - qG) * qInvBtTmG ≈ ofNat 1) ∧
    (ofNat 0 - qKappa * qXMinMark ≤q ofNat 2 * qC0) ∧
    (ofNat 0 <q qC0m - qC1m * (ofNat 1 + (qB + qG) * qInvBeta) * qKappa) ∧
    (mkQ 5 (8 * 73728 * 73728) ≤q mkQ 3 20 * (qAux - qLam)) ∧
    (mkQ 5 (8 * 73728 * 73728) + mkQ 3 (100000 * 4 * 73728) ≤q mkQ 2 5 * (qAux - qLam)) ∧
    (mkQ 5 (8 * 73728 * 73728) + mkQ 1 (1000000 * 4 * 73728) ≤q mkQ 3 4 * (qAux - qLam)) ∧
    (qPosCurvUB <q qNegCurvLB) :=
  ⟨eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide),
   eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), le_of_leB (by decide),
   lt_of_ltB (by decide), le_of_leB (by decide), le_of_leB (by decide),
   le_of_leB (by decide), lt_of_ltB (by decide)⟩

end Solution

end
