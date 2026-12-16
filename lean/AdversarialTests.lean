module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Behrend4cV3.CertParams

@[expose] public section

namespace Behrend4cV3.AdversarialTests

open Behrend4cV3.Q
open Behrend4cV3.CertParams

/-- **9th-Decimal Sharpness Refutation Inside the Kernel:**
Proves `¬(ofNat 8 * lnInvLamLB ≤q qTargetC4cTight * qTargetC4cTight * ln2UB)`, establishing that
`C_4c < 2.505332198` is strictly FALSE for `λ = 580,518,449 / 10^9` (so `2.505332199` is 9th-decimal sharp!). -/
theorem refutes_over_tight_c4c_target :
    ¬(ofNat 8 * lnInvLamLB ≤q qTargetC4cTight * qTargetC4cTight * ln2UB) := by
  have h := v3_4c_sharpness_lower
  unfold Q.lt Q.le at *
  omega

/-- **Refutation of Dropping Marked-Memory Floor Hypothesis `-(κ * x_min) ≤ hm`:**
Exhibits an explicit counterexample where violating `-(κ * x_min) ≤ hm` makes `h'₁ + h'₂ + h'₃ < 0`! -/
theorem refutes_dropping_marked_memory_floor :
    ∃ κ x_min x₁ x₂ x₃ hm h'₁ h'₂ h'₃ : Int,
      0 ≤ κ ∧ x₁ + x₂ + x₃ ≤ 0 ∧ x_min ≤ x₁ ∧
      h'₁ = hm ∧ h'₂ = -(κ * x₂) ∧ h'₃ = -(κ * x₃) ∧
      h'₁ + h'₂ + h'₃ < 0 :=
  ⟨7, 41, 42, -21, -21, -500, -500, 147, 147,
   by omega, by omega, by omega, rfl, rfl, rfl, by omega⟩

end Behrend4cV3.AdversarialTests

end
