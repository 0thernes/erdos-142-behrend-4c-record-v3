module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Behrend4cV3.CarryExclusion
public import Behrend4cV3.QuadraticSignedReduction

@[expose] public section

namespace Behrend4cV3.NonVacuity

open Behrend4cV3.CarryExclusion
open Behrend4cV3.QuadraticSignedReduction

/-- Witness proving `lemma1_lemma2_marked_memory_safety` has non-vacuous hypotheses (mixed unmarked & marked). -/
theorem nonvac_marked_memory_safety :
    ∃ κ x_min x₁ x₂ x₃ hm₁ hm₂ hm₃ h'₁ h'₂ h'₃ : Int,
      0 ≤ κ ∧ x₁ + x₂ + x₃ ≤ 0 ∧
      (h'₁ = -(κ * x₁) ∨ (h'₁ = hm₁ ∧ x_min ≤ x₁ ∧ -(κ * x_min) ≤ hm₁)) ∧
      (h'₂ = -(κ * x₂) ∨ (h'₂ = hm₂ ∧ x_min ≤ x₂ ∧ -(κ * x_min) ≤ hm₂)) ∧
      (h'₃ = -(κ * x₃) ∨ (h'₃ = hm₃ ∧ x_min ≤ x₃ ∧ -(κ * x_min) ≤ hm₃)) :=
  ⟨7, 41, 45, -20, -30, -90, 0, 0, -90, 140, 210,
   by decide, by decide, Or.inr ⟨rfl, by decide, by decide⟩, Or.inl (by decide), Or.inl (by decide)⟩

/-- Witness proving `quad_pos_h_integral_bound` and `x_star_jump_elimination` have non-vacuous hypotheses. -/
theorem nonvac_quad_and_xstar :
    (∃ _M0 M1 b2 h κ : Int, 0 ≤ M1 ∧ b2 ≤ 0 ∧ 0 ≤ h ∧ h ≤ κ) ∧
    (∃ Sr Qr epsr c0p c1p h : Int, Sr + epsr ≤ c0p ∧ Qr ≤ c1p ∧ 0 ≤ h) :=
  ⟨⟨1000, 500, -197, 5, 7, by omega, by omega, by omega, by omega⟩,
   ⟨216537, 409363, 1, 216560, 411500, 7, by omega, by omega, by omega⟩⟩

end Behrend4cV3.NonVacuity

end
