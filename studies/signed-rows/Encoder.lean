-- SPDX-License-Identifier: Apache-2.0
import Rows
open MeasureTheory Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ScaledGW
noncomputable section


def rep (x : C) : ℝ := (AddCircle.measurableEquivIoc 1 (-1/8) x).val
theorem rep_lo (x : C) : -(1/8) ≤ rep x := by
  have h := (AddCircle.measurableEquivIoc 1 (-1/8) x).property.1
  unfold rep
  linarith
theorem rep_coe (x : C) : (rep x : C) = x :=
  (AddCircle.measurableEquivIoc 1 (-1/8)).symm_apply_apply x
theorem rep_meas : Measurable rep := measurable_subtype_coe.comp
  (AddCircle.measurableEquivIoc 1 (-1/8)).measurable
def half : C := ((1/2:ℝ) : C)
def τ (d : ℕ) : Torus d := fun _ => half
def foldTail {d : ℕ} (s : State) (w : ℝ) (x : Torus d) : Torus d :=
  if hi s w then τ d + (-2 : ℤ) • x else x
def bit (s : State) (w : ℝ) : ℕ := if hi s w then 1 else 0
def front {n : ℕ} (x : Torus (n+1)) := rep (x 0)
def rest {n : ℕ} (x : Torus (n+1)) : Torus n := fun i => x i.succ
def tailAt {n : ℕ} (s : State) (x : Torus (n+1)) := foldTail s (front x) (rest x)
def nextAt {n : ℕ} (s : State) (x : Torus (n+1)) := step s (front x)
def seed : Set C := {u | rep u ∈ Ioo 0 (1/7)}
def domain : (n : ℕ) → State → Set (Torus (n+1))
  | 0, _ => {x | x 0 ∈ seed}
  | n+1, s => {x | live s (front x) ∧ tailAt s x ∈ domain n (nextAt s x)}
def row : (n : ℕ) → State → Row (n+1)
  | 0, _ => fun _ x => front x
  | n+1, s => Fin.cases front fun i x => row n (nextAt s x) i (tailAt s x)
def tag : (n : ℕ) → State → Tag (n+1)
  | 0, _ => fun _ _ => 0
  | n+1, s => Fin.cases (fun _ => 0) fun i x =>
      2 * tag n (nextAt s x) i (tailAt s x) + bit s (front x)

variable {n : ℕ}
theorem split_dom {x : Torus (n+2)} {s : State} (h : x ∈ domain (n+1) s) :
    live s (front x) ∧ tailAt s x ∈ domain n (nextAt s x) := by
  rw [domain] at h
  exact h

lemma int_lift (r : ℝ) (h : (r : C) = 0) : ∃ k : ℤ, r = k := by
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  exact ⟨k, by simpa only [zsmul_eq_mul,mul_one] using hk.symm⟩
lemma one_c : ((1:ℝ) : C) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨1,one_zsmul _⟩
lemma front_eq {x y z : Torus (n+1)} (h : x+z = y+y) :
    ∃ k : ℤ, front x + front z - 2*front y = k := by
  apply int_lift
  rw [two_mul,AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_add]
  simp only [front,rep_coe]
  exact sub_eq_zero.mpr (congrFun h 0)
lemma half_sum {x y z : Torus (n+1)} (h : x+y+z = τ (n+1)) :
    ∃ k : ℤ, front x + front y + front z - 1/2 = k := by
  apply int_lift
  rw [AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_add]
  simp only [front,rep_coe]
  exact sub_eq_zero.mpr (congrFun h 0)

theorem no_half_sum (n : ℕ) (a b c : State) (h : Balanced a b c)
    (x y z : Torus (n+1)) (hx : x ∈ domain n a) (hy : y ∈ domain n b)
    (hz : z ∈ domain n c) (he : x + y + z = τ (n+1)) : False := by
  induction n generalizing a b c with
  | zero =>
    obtain ⟨k,hk⟩ := half_sum he
    rw [domain] at hx hy hz
    change front x ∈ Ioo 0 (1/7) at hx
    change front y ∈ Ioo 0 (1/7) at hy
    change front z ∈ Ioo 0 (1/7) at hz
    have hl : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith [hx.1,hy.1,hz.1])
    have hu : k < (0:ℤ) := by exact_mod_cast (show (k:ℝ) < 0 by linarith [hx.2,hy.2,hz.2])
    omega
  | succ n ih =>
    obtain ⟨k,hk⟩ := half_sum he
    obtain ⟨hu,hx'⟩ := split_dom hx
    obtain ⟨hv,hy'⟩ := split_dom hy
    obtain ⟨hw,hz'⟩ := split_dom hz
    obtain ⟨hl,hr,H⟩ := balanced_row h hu hv hw
    have hkl : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
    have hku : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
    have heq : k = 0 := by omega
    rw [heq,Int.cast_zero] at hk
    obtain ⟨h1,h2,h3,hbal⟩ := H (sub_eq_zero.mp hk)
    have e : tailAt a x + tailAt b y + tailAt c z = τ (n+1) := by
      simp only [tailAt,foldTail,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3]
      exact funext fun i => congrFun he i.succ
    exact ih _ _ _ hbal _ _ _ hx' hy' hz' e

theorem front_range (n : ℕ) (s : State)
    (x y z : Torus (n+1)) (hx : x ∈ domain n s) (hy : y ∈ domain n s)
    (hz : z ∈ domain n s) (he : x + z = y+y) :
    -1 < front x + front z - 2*front y ∧ front x + front z - 2*front y < 2 := by
  cases n with
  | zero =>
    rw [domain] at hx hy hz
    change front x ∈ Ioo 0 (1/7) at hx
    change front y ∈ Ioo 0 (1/7) at hy
    change front z ∈ Ioo 0 (1/7) at hz
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]
  | succ n =>
    obtain ⟨hu,hx'⟩ := split_dom hx
    obtain ⟨hv,hy'⟩ := split_dom hy
    obtain ⟨hw,hz'⟩ := split_dom hz
    obtain ⟨k,hk⟩ := front_eq he
    have hb : capW s ≤ floorW s + 3/4 := min_le_left _ _
    refine ⟨?_,by linarith only [hu.2.1,hv.1,hw.2.1,hb]⟩
    by_contra! H
    have hkl : (-2:ℤ) < k := by
      exact_mod_cast (show (-2:ℝ) < k by linarith only [hk,hu.1,hv.2.1,hw.1,hb])
    have hku : k ≤ (-1:ℤ) := by exact_mod_cast (show (k:ℝ) ≤ -1 by linarith)
    have heq : k = -1 := by omega
    rw [heq,Int.cast_neg,Int.cast_one] at hk
    obtain ⟨h1,h2,h3,hbal⟩ := carry s hu hv hw hk
    apply no_half_sum n _ _ _ hbal _ _ _ hx' hy' hz'
    simp only [tailAt,foldTail,ite_eq_right h1,ite_eq_left h2,ite_eq_right h3,neg_smul,
      two_smul]
    have er : rest x + rest z = rest y + rest y := funext fun i => congrFun he i.succ
    rw [← er]
    abel

#print axioms front_range
end
end ScaledGW
