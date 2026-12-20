-- SPDX-License-Identifier: Apache-2.0
import Lift
import Measurable
open MeasureTheory Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ScaledGW
noncomputable section

theorem align (n : ℕ) (s : State) (i : Fin (n+1)) (x y z : Torus (n+1))
    (hx : x ∈ domain n s) (hy : y ∈ domain n s) (hz : z ∈ domain n s)
    (he : x+z=y+y) (hp : PrefixEq (row n s) i x y z) :
    tag n s i x = tag n s i y ∧ tag n s i z = tag n s i y ∧
      -1 < row n s i x + row n s i z - 2*row n s i y ∧
      row n s i x + row n s i z - 2*row n s i y < 2 := by
  induction n generalizing s with
  | zero =>
    exact ⟨rfl,rfl,front_range 0 s x y z hx hy hz he⟩
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [row,tag,Fin.cases_zero]
      exact ⟨trivial,trivial,front_range _ s x y z hx hy hz he⟩
    | succ i =>
      obtain ⟨e1,e2⟩ := hp 0 (Fin.succ_pos i)
      simp only [row,Fin.cases_zero] at e1 e2
      have h1 : nextAt s x = nextAt s y := by rw [nextAt,nextAt,e1]
      have h2 : nextAt s z = nextAt s y := by rw [nextAt,nextAt,e2]
      have hx' := (split_dom hx).2
      have hz' := (split_dom hz).2
      rw [h1] at hx'
      rw [h2] at hz'
      have htail : tailAt s x + tailAt s z = tailAt s y + tailAt s y := by
        rw [tail_eq,tail_eq,tail_eq,e1,e2]
        exact action_ap _ _ _ _ he
      have hp' : PrefixEq (row n (nextAt s y)) i (tailAt s x) (tailAt s y) (tailAt s z) := by
        intro j hj
        have h := hp j.succ (Fin.succ_lt_succ_iff.mpr hj)
        simpa only [row,Fin.cases_succ,h1,h2] using h
      obtain ⟨r1,r2,range⟩ := ih _ _ _ _ _ hx' (split_dom hy).2 hz' htail hp'
      simp only [row,tag,Fin.cases_succ,h1,h2,e1,e2,r1,r2,true_and]
      exact range

lemma row_floor (n : ℕ) (s : State) (i : Fin (n+1)) (x : Torus (n+1)) :
    -(1/8:ℝ) ≤ row n s i x := by
  induction n generalizing s with
  | zero => exact rep_lo _
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [row,Fin.cases_zero]; exact rep_lo _
    | succ i => simp only [row,Fin.cases_succ]; exact ih _ _ _

theorem signed_trace (n : ℕ) (s : State) : Trace (domain n s) (2^n) (row n s) (tag n s) := by
  refine ⟨fun i => (m_row n (fun _ => s) id measurable_const measurable_id i).1,
    fun i => (m_row n (fun _ => s) id measurable_const measurable_id i).2,
    fun i x _ => row_floor _ _ _ _,fun i x hx y hy z hz => align n s i x y z hx hy hz,?_⟩
  intro i x _ y _ z _ he h1 h2
  obtain ⟨hk,hb⟩ := lift_all n s s s i x y z he h1 h2
  have h := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow,sq_abs] at h
  exact ⟨hk,h⟩

#print axioms signed_trace
end
end ScaledGW
