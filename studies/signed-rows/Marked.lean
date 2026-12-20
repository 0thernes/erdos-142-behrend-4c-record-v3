-- SPDX-License-Identifier: Apache-2.0
import Catalogue
open MeasureTheory Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ScaledGW
noncomputable section
open Classical

def admissible (s : State) : Prop :=
  -1 ≤ Zs s ∧ Zs s ≤ 1 ∧ mem s ≤ κ ∧ eff s ≤ B * Xs s + 1/10
def segment (y : ℝ) : Prop := 0 < y ∧ y < 3/4 ∧ y ≠ 1/2
def markMem (t : ℝ) := -(9/10000)*(1-t/T)
def route (t y : ℝ) : State :=
  if 1/2 < y then (8/3-4*y-2*t,-2,t,-2*markMem t)
  else (2*y-1/3+t,1,t,markMem t)
def markRow (F : State → ℝ≥0∞) (t : ℝ) :=
  ∫⁻ u : C, if segment (rep u) then F (route t (rep u)) else 0

lemma marked_edges {s : State} (ha : admissible s) (ho : 0 < out s) :
    floorW s = (out s - g * Zs s)/2 ∧ capW s = floorW s + 3/4 ∧
    -(1/8) ≤ floorW s ∧ floorW s ≤ 1/8 ∧ mNext s = markMem (out s) := by
  obtain ⟨hz,hz',hm,he⟩ := ha
  have e : out s = min T (eff s - 1/2) := by
    unfold out at ho ⊢
    exact max_eq_right (le_of_lt ((lt_max_iff.mp ho).resolve_left (lt_irrefl _)))
  have ht : out s ≤ T := e.trans_le (min_le_left _ _)
  have hf : out s ≤ eff s - 1/2 := e.trans_le (min_le_right _ _)
  have hx : 1/4 < Xs s := by unfold B at he; linarith
  have hfloor : floorW s = (out s - g * Zs s)/2 := by
    unfold floorW
    rw [← e,max_eq_right]
    unfold Xs at hx
    unfold κ at hm
    unfold g B
    linarith only [ho,hm,hx]
  have hb : capW s = floorW s + 3/4 := by
    unfold capW
    rw [min_eq_left]
    linarith only [hfloor,hf]
  refine ⟨hfloor,hb,?_,?_,?_⟩
  · unfold g B at hfloor
    linarith only [hz,hfloor,ho]
  · unfold T at ht
    unfold g B at hfloor
    linarith only [hz',hfloor,ht]
  · unfold mNext markMem
    rw [ite_eq_left ho,max_eq_right]
    unfold κ T
    linarith only [ho,hx]

lemma shifted_rep (u : C) (a : ℝ) (h : rep u + a ∈ Ioc (-1/8) (-1/8+1)) :
    rep (u+(a:C)) = rep u + a := by
  let e := AddCircle.measurableEquivIoc 1 (-1/8)
  have he : e.symm ⟨rep u + a,h⟩ = u+(a:C) := by
    change ((rep u + a : ℝ) : C) = _
    rw [AddCircle.coe_add,rep_coe]
  exact congrArg Subtype.val ((congrArg e he.symm).trans (e.apply_symm_apply _))

theorem mark_row_le (F : State → ℝ≥0∞) (s : State) (ha : admissible s)
    (ho : 0 < out s) : markRow F (out s) ≤ applyRow F s := by
  obtain ⟨hf,hc,hl,hu,hm⟩ := marked_edges ha ho
  let a : C := ((floorW s : ℝ) : C)
  have mp : MeasurePreserving (MeasurableEquiv.addRight a) :=
    measurePreserving_add_right volume a
  unfold markRow applyRow
  conv_rhs => rw [MeasurePreserving.lintegral_map_equiv _ (MeasurableEquiv.addRight a) mp]
  apply lintegral_mono
  intro u
  change (if segment (rep u) then F (route (out s) (rep u)) else 0) ≤
    if live s (rep (u + (floorW s:C))) then F (step s (rep (u+(floorW s:C)))) else 0
  by_cases h : segment (rep u)
  · rw [ite_eq_left h,shifted_rep _ _ (by constructor <;> linarith [h.1,h.2.1])]
    have hv : live s (rep u + floorW s) := by
      unfold live
      exact ⟨by linarith [h.1],by linarith [h.2.1],fun e => h.2.2 (by linarith)⟩
    rw [ite_eq_left hv]
    apply le_of_eq
    congr 1
    have hh : hi s (rep u + floorW s) ↔ 1/2 < rep u := by unfold hi;constructor <;> intro <;> linarith
    unfold step route
    rw [hm]
    by_cases hhi : 1/2 < rep u
    · rw [ite_eq_left hhi,ite_eq_left (hh.mpr hhi)]
      simp only [highZ,hf,Prod.mk.injEq,and_true]
      ring
    · rw [ite_eq_right hhi,ite_eq_right (mt hh.mp hhi)]
      simp only [lowZ,hf,Prod.mk.injEq,and_true]
      ring
  · rw [ite_eq_right h]
    exact zero_le
#print axioms mark_row_le
end
end ScaledGW
