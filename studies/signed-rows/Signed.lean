-- SPDX-License-Identifier: Apache-2.0
import Volume
open MeasureTheory Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ScaledGW
noncomputable section
open Classical

structure Profile (ρ : ℝ) where
  F : State → ℝ≥0∞
  bounded : ∀ s, F s ≤ 1
  positive : ∃ s, 0 < F s
  sub : ∀ s, ENNReal.ofReal ρ * F s ≤ applyRow F s

theorem mass_le (n : ℕ) (s : State) : mass n s ≤ ENNReal.ofReal (1/7) := by
  induction n generalizing s with
  | zero => exact (mass_seed s).le
  | succ n ih =>
    rw [mass_succ,applyRow]
    calc
      _ ≤ ∫⁻ _ : C, ENNReal.ofReal (1/7) := by
        apply lintegral_mono
        intro u
        dsimp only
        split
        · exact ih _
        · exact zero_le
      _ = _ := by simp [C]

theorem mass_ge {ρ : ℝ} (h : Profile ρ) (n : ℕ) (s : State) :
    ENNReal.ofReal (1/7) * (ENNReal.ofReal ρ)^n * h.F s ≤ mass n s := by
  induction n generalizing s with
  | zero =>
    rw [mass_seed,pow_zero,mul_one]
    exact mul_le_of_le_one_right (zero_le) (h.bounded _)
  | succ n ih =>
    rw [mass_succ,pow_succ,← mul_assoc, mul_assoc _ (ENNReal.ofReal ρ)]
    refine le_trans (mul_le_mul_of_nonneg_left (h.sub s) (zero_le)) ?_
    unfold applyRow
    refine (lintegral_const_mul_le _ _).trans ?_
    apply lintegral_mono
    intro u
    dsimp only
    split
    · exact ih _
    · simp

theorem signed_blocks {ρ : ℝ} (hp : 0 < ρ) (h1 : ρ < 1) (h : Profile ρ) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ d : ℕ in atTop, TowerBlock ρ m d := by
  obtain ⟨s,hs⟩ := h.positive
  have hfin : h.F s ≠ ∞ := ne_of_lt ((h.bounded s).trans_lt ENNReal.one_lt_top)
  have hpos : 0 < (h.F s).toReal := ENNReal.toReal_pos hs.ne' hfin
  refine ⟨(h.F s).toReal/14, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with d hd
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  refine trace_block (by positivity) (signed_trace n s) (measurable_dom n s)
    (by positivity) ?_ ?_
  · have hlow := ENNReal.toReal_mono (measure_ne_top volume _) (mass_ge h n s)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/7)] at hlow
    refine lt_of_lt_of_le ?_ hlow
    rw [pow_succ]
    have h0 : 0 < ρ^n * (h.F s).toReal := by positivity
    nlinarith only [mul_lt_mul_of_pos_left h1 h0, h0]
  · have hhigh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mass_le n s)
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/7)] at hhigh
    exact lt_of_le_of_lt hhigh (by norm_num)

theorem signed_interval {ρ c : ℝ} (hp : 0 < ρ) (h1 : ρ < 1) (h : Profile ρ)
    (hc : 2 * Real.sqrt (2 * Real.log (1 / ρ)) < c) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2*y → x = z) ∧
      (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log N)) ≤ S.card := by
  obtain ⟨_,hm,hb⟩ := signed_blocks hp h1 h
  exact tower_interval hp h1 hm hb hc

#print axioms signed_interval
end
end ScaledGW
