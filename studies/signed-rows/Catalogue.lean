-- SPDX-License-Identifier: Apache-2.0
import Signed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Additive.AP.Three.Defs
open MeasureTheory Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ScaledGW
noncomputable section

def growth : ℝ := 580518449 / 10^9
def target : ℝ := 2505332199 / 10^9
def naturalTarget : ℝ := 208582587425 / 10^11

theorem growth_bound : 2 * Real.sqrt (2 * Real.log (1/growth)) < naturalTarget := by
  have e : 1/growth < Real.exp (naturalTarget^2/8) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by positivity) 11)
    norm_num [growth,naturalTarget,Finset.sum_range_succ,Nat.factorial]
  have h := Real.log_lt_log (by norm_num [growth]) e
  rw [Real.log_exp] at h
  have r := Real.sq_sqrt (show 0 ≤ 2 * Real.log (1/growth) by
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num [growth])))
  have hc : 0 < naturalTarget := by norm_num [naturalTarget]
  nlinarith only [r,h,hc,Real.sqrt_nonneg (2 * Real.log (1/growth))]

theorem comparison : naturalTarget < target * Real.sqrt (Real.log 2) := by
  have h := Real.log_two_gt_d9
  have hsq := Real.sq_sqrt (show 0 ≤ Real.log 2 by linarith)
  norm_num [naturalTarget,target]
  nlinarith only [Real.sqrt_nonneg (Real.log 2),h,hsq]

theorem catalogue (F : Profile growth) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) *
      (2:ℝ) ^ (-target * Real.sqrt (Real.log N / Real.log 2)) ≤ (rothNumberNat N : ℝ) := by
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hs := signed_interval (by norm_num [growth] : 0 < growth)
    (by norm_num [growth]) F (growth_bound.trans comparison)
  filter_upwards [hs,eventually_ge_atTop 1] with N hn hn1
  obtain ⟨S,hsub,hfree,hsize⟩ := hn
  have hf : ThreeAPFree (S : Set ℕ) := by
    refine threeAPFree_iff_eq_right.mpr ?_
    intro a ha b hb c hc eq
    exact hfree _ ha _ hb _ hc (by rw [two_mul];exact eq)
  have hr : S.card ≤ rothNumberNat N :=
    ThreeAPFree.le_rothNumberNat S hf (fun _ hx => Finset.mem_range.mp (hsub hx)) rfl
  have hn0 : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hne : Real.sqrt (Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have heq : Real.log 2 * (-target * Real.sqrt (Real.log N / Real.log 2)) =
      -(target * Real.sqrt (Real.log 2)) * Real.sqrt (Real.log N) := by
    rw [Real.sqrt_div hn0]
    field_simp
    nlinarith only [congrArg (fun x => target * Real.sqrt (Real.log N) * x) (Real.sq_sqrt h2.le)]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),heq]
  exact hsize.trans (by exact_mod_cast hr)

#print axioms growth_bound
#print axioms catalogue
end
end ScaledGW
