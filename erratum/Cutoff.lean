-- SPDX-License-Identifier: MIT
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A local diagnostic of the negative-memory branch in the 16 December text.
The row functional is arbitrary, with incoming memory entering through p.
The bounds on W(A_r), Q_-(r) and c_cub are hypotheses for the analytic estimate.
The rational witness is checked separately by check.py. -/
namespace Cutoff
noncomputable section
def r : ℝ := 6793/18432
def B : ℝ := 2048/1725
def β : ℝ := 9216/6793
def g : ℝ := B - β
def κ : ℝ := 7/1000
def lam : ℝ := 580518449/1000000000
def A : ℝ := g*r-1/3
def p (h : ℝ) := max (h/2) (min (β*r/2-1/4) ((37/3450-g*r)/2))
def S (v : ℝ) := (v + κ*r*(267574/1000000-151780/1000000*A))/(2*lam)
def delta (v Q c : ℝ) := κ*(S v - κ*Q - (28/1000000)*κ*r - c*κ^2*r^2)

/-- At the unmarked cutoff the row is independent of negative memory. -/
theorem collapse {h : ℝ} (hh : h ≤ 0) : p h = 0 := by
  have e : β*r/2-1/4 = 0 := by norm_num [β,r]
  have t : 0 ≤ (37/3450-g*r)/2 := by norm_num [g,β,r,B]
  unfold p
  rw [e, min_eq_left t, max_eq_right (by linarith : h/2 ≤ 0)]

theorem valid : B*r < 1/2 ∧ 0 < κ ∧ 0 < lam ∧
    ¬(r-κ/β < r ∧ r < r) := by norm_num [B,r,κ,β,lam]

theorem strict_gap {v Q c : ℝ} (hv : 3/20 ≤ v) (hq : Q ≤ 1) (hc : c ≤ 1) :
    8/10000 < delta v Q c := by
  norm_num [delta,S,κ,r,A,g,B,β,lam]
  linarith

theorem printed_fails (row : ℝ → ℝ) {v Q c : ℝ}
    (hv : 3/20 ≤ v) (hq : Q ≤ 1) (hc : c ≤ 1) :
    ¬ row (p (-κ)) - row (p 0) ≥ lam * delta v Q c := by
  have hd : 0 < delta v Q c := lt_trans (by norm_num) (strict_gap hv hq hc)
  rw [collapse (neg_nonpos.mpr valid.2.1.le), collapse (le_refl 0), sub_self]
  exact not_le_of_gt (mul_pos valid.2.2.1 hd)

/-- The strict indicator in the h < 0 branch kills the shift at r. -/
theorem corrected (row : ℝ → ℝ) {h : ℝ} (hh : h < 0) (z : ℝ) :
    row (p h) - row (p 0) = lam * (if r < r then z else 0) := by
  rw [collapse hh.le, collapse (le_refl 0), sub_self, ite_eq_right (lt_irrefl r), mul_zero]

theorem base_progression :
    (1/6:ℝ) < 1/4 ∧ (1/4:ℝ) < 1/3 ∧ (1/3:ℝ) < 5/12 ∧ (5/12:ℝ) < 1/2 ∧
    (1/4:ℝ) + 5/12 = 2*(1/3) := by norm_num

end
end Cutoff

#print axioms Cutoff.printed_fails
#print axioms Cutoff.corrected
#print axioms Cutoff.base_progression
