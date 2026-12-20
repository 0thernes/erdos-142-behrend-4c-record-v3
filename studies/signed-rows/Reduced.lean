-- SPDX-License-Identifier: Apache-2.0
import Marked
open MeasureTheory Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ScaledGW
noncomputable section
open Classical

abbrev R := ENNReal.ofReal growth
def plain (x h : ℝ) : State := (x,1,0,h)
def support (x h : ℝ) : Prop := -1/2 ≤ x ∧ x ≤ 5/6 ∧ |h| ≤ κ
structure Pair where
  f : ℝ → ℝ → ℝ≥0∞
  H : ℝ → ℝ≥0∞
  fb : ∀ x h, f x h ≤ 1
  hb : ∀ t, H t ≤ 1
  pos : 0 < f 0 0

variable (p : Pair)

def base (s : State) :=
  if 0 < out s then (if admissible s then p.H (out s) else 0)
  else if support (Xs s) (mem s) then p.f (Xs s) (mem s) else 0

-- Multiplying by R avoids any need for reciprocals or almost-everywhere division.
def extend (s : State) :=
  if mark s = 0 ∨ 0 < out s then R * base p s else applyRow (base p) s

theorem row_bound (s : State) : base p s ≤ 1 := by
  unfold base
  split_ifs
  · exact p.hb _
  · exact zero_le
  · exact p.fb _ _
  · exact zero_le

theorem scale_row (s : State) (ho : out s = 0) :
    R * applyRow (base p) s ≤ applyRow (extend p) s := by
  unfold applyRow
  refine (lintegral_const_mul_le _ _).trans ?_
  apply lintegral_mono
  intro u
  have hm : mark (step s (rep u)) = 0 := by
    unfold step
    split <;> exact ho
  simp only [extend,hm,true_or,ite_true]
  split <;> simp

lemma plain_apply (s : State) (ht : mark s = 0) :
    applyRow (base p) (plain (Xs s) (mem s)) = applyRow (base p) s ∧
    out (plain (Xs s) (mem s)) = out s := by
  have e : Xs s = Zs s := by simp [Xs,ht]
  have a : eff s = B * Zs s := by simp [eff,surplus,ht,δ]
  have b : eff (plain (Xs s) (mem s)) = B * Zs s := by
    simp [eff,surplus,plain,mark,Zs,δ,e]
  have h : out (plain (Xs s) (mem s)) = out s := by rw [out,out,a,b]
  refine ⟨?_,h⟩
  have f : floorW (plain (Xs s) (mem s)) = floorW s := by
    rw [floorW,floorW,ht,a,b]
    simp only [plain,mem,mark,Zs,mul_zero,sub_zero,e]
  have c : capW (plain (Xs s) (mem s)) = capW s := by
    rw [capW,capW,f,a,b]
    simp [plain,Zs] at e ⊢
    rw [e]
  have m : mNext (plain (Xs s) (mem s)) = mNext s := by
    rw [mNext,mNext,h]
    simp [plain,Xs,Zs,sig,mark]
  have z : Zs (plain (Xs s) (mem s)) = Zs s := e
  unfold applyRow
  apply lintegral_congr
  intro u
  simp only [live,step,hi,lowZ,highZ,f,c,h,m,z]
  repeat' first | rfl | split
  symm
  apply ite_eq_right
  assumption

def Ordinary : Prop := ∀ x h, support x h → out (plain x h) = 0 →
    R * p.f x h ≤ applyRow (base p) (plain x h)

def Marked : Prop := ∀ t, 0 < t → t ≤ T → R * (R * p.H t) ≤ markRow (extend p) t

def realize (ho : Ordinary p) (hm : Marked p) : Profile growth where
  F := extend p
  bounded := by
    intro s
    unfold extend
    split
    · exact (mul_le_of_le_one_right zero_le (row_bound p _)).trans (by norm_num [R,growth])
    · unfold applyRow
      calc
        _ ≤ ∫⁻ _ : C, (1:ℝ≥0∞) := by
          apply lintegral_mono
          intro u
          dsimp only
          split
          · exact row_bound p _
          · exact zero_le
        _ = _ := by simp [C]
  positive := by
    refine ⟨plain 0 0,?_⟩
    have z : out (plain 0 0) = 0 := by
      norm_num [out,eff,plain,δ,surplus,mark,Zs,T]
    have h : support 0 0 := by norm_num [support,κ]
    have g0 : 0 < R := by norm_num [R,growth]
    have mk : mark (plain 0 0) = 0 := rfl
    have x : Xs (plain 0 0) = 0 := by norm_num [Xs,plain,Zs,sig,mark]
    have mm : mem (plain 0 0) = 0 := rfl
    simp only [extend,mk,true_or,ite_true,base,z,lt_self_iff_false,ite_false,x,mm,h]
    exact pos_iff_ne_zero.mpr (mul_ne_zero g0.ne' p.pos.ne')
  sub := by
    intro s
    by_cases h : 0 < out s
    · have hu : out s ≤ T := max_le (by norm_num [T]) (min_le_left _ _)
      rw [extend,ite_eq_left (Or.inr h),base,ite_eq_left h]
      split
      next ha => exact (hm _ h hu).trans (mark_row_le _ _ ha h)
      next => simp
    · have hz : out s = 0 := le_antisymm (not_lt.mp h) (le_max_left _ _)
      refine le_trans ?_ (scale_row p s hz)
      unfold extend
      split
      next ht =>
        obtain ⟨e,o⟩ := plain_apply p s (ht.resolve_right h)
        rw [base,ite_eq_right h]
        split
        next hs =>
          rw [← e]
          exact mul_le_mul_of_nonneg_left (ho _ _ hs (o.trans hz)) zero_le
        next => simp
      next => exact le_rfl

theorem reduced_catalogue (ho : Ordinary p) (hm : Marked p) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) *
      (2:ℝ) ^ (-target * Real.sqrt (Real.log N / Real.log 2)) ≤ (rothNumberNat N : ℝ) :=
  catalogue (realize p ho hm)

#print axioms reduced_catalogue
end
end ScaledGW
