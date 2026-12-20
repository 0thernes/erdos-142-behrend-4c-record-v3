-- SPDX-License-Identifier: Apache-2.0
import Encoder
open MeasureTheory Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ScaledGW
noncomputable section


variable {n : ℕ}
lemma front_bound (x z : Torus (n+1)) (L : ℕ) :
    ‖L • (z 0 - x 0)‖ ≤ (L:ℝ)*|front z - front x| := by
  refine norm_nsmul_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he : ((front z - front x : ℝ) : C) = z 0 - x 0 := by
    rw [AddCircle.coe_sub]
    simp only [front,rep_coe]
  rw [← he]
  rcases le_total |front z - front x| (|(1:ℝ)| / 2) with h|h
  · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr h).le
  · exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans h

def action (k : ℕ) (x : Torus n) := if k = 1 then τ n + (-2:ℤ) • x else x
theorem tail_eq (s : State) (x : Torus (n+1)) :
    tailAt s x = action (bit s (front x)) (rest x) := by
  by_cases h : hi s (front x) <;> simp [tailAt,bit,action,foldTail,h]
theorem action_ap (k : ℕ) (x y z : Torus (n+1)) (he : x + z = y + y) :
    action k (rest x) + action k (rest z) = action k (rest y) + action k (rest y) := by
  have er : rest x + rest z = rest y + rest y := funext fun i => congrFun he i.succ
  unfold action
  split
  · rw [add_add_add_comm,← smul_add,er,smul_add]
    abel
  · exact er
lemma action_bound (k L : ℕ) (x z : Torus (n+1)) (i : Fin n) :
    ‖(L*2) • (z i.succ - x i.succ)‖ ≤
      2 * ‖L • (action k (rest z) i - action k (rest x) i)‖ := by
  unfold action
  split
  · rw [Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
    change ‖(L*2) • (z i.succ - x i.succ)‖ ≤
      2 * ‖L • ((-2 : ℤ) • z i.succ - (-2 : ℤ) • x i.succ)‖
    rw [← smul_sub,neg_smul,smul_neg,norm_neg,mul_smul,two_smul,two_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  · rw [mul_comm L,mul_smul,two_smul,two_mul]
    exact norm_add_le _ _
theorem lift_all (n : ℕ) (a b c : State) (i : Fin (n+1)) (x y z : Torus (n+1))
    (he : x + z = y + y) (h1 : tag n a i x = tag n b i y) (h2 : tag n c i z = tag n b i y) :
    (∃ k : ℤ, row n a i x + row n c i z - 2*row n b i y = k) ∧
    ‖(2^n:ℕ) • (z i - x i)‖ ≤ ((2^n:ℕ):ℝ)*|row n c i z - row n a i x| := by
  induction n generalizing a b c with
  | zero =>
    rw [show i = 0 by omega]
    simp only [row]
    exact ⟨front_eq he,front_bound x z _⟩
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [row,Fin.cases_zero]
      exact ⟨front_eq he,front_bound x z _⟩
    | succ i =>
      simp only [tag,Fin.cases_succ] at h1 h2
      simp only [row,Fin.cases_succ]
      have hb (s : State) (w : ℝ) : bit s w ≤ 1 := by unfold bit; split <;> decide
      have ha := hb a (front x)
      have hd := hb b (front y)
      have hc := hb c (front z)
      have e1 : bit a (front x) = bit b (front y) := by omega
      have e2 : bit c (front z) = bit b (front y) := by omega
      have he' : tailAt a x + tailAt c z = tailAt b y + tailAt b y := by
        rw [tail_eq,tail_eq,tail_eq,e1,e2]
        exact action_ap _ x y z he
      obtain ⟨hrow,hn⟩ := ih (nextAt a x) (nextAt b y) (nextAt c z) i _ _ _ he' (by omega) (by omega)
      refine ⟨hrow,?_⟩
      have hm := action_bound (bit b (front y)) (2^n) x z i
      rw [← e2] at hm
      have ee : action (bit c (front z)) (rest x) = tailAt a x := by rw [tail_eq,e1,e2]
      rw [ee,← tail_eq] at hm
      rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_comm _ (2:ℝ),mul_assoc]
      exact hm.trans (mul_le_mul_of_nonneg_left hn (by norm_num))

#print axioms lift_all
end
end ScaledGW
