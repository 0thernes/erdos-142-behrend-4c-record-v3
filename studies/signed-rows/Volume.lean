-- SPDX-License-Identifier: Apache-2.0
import Aligned
open MeasureTheory MeasureTheory.Measure Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ScaledGW
noncomputable section
open Classical

def mass (n : ℕ) (s : State) : ℝ≥0∞ := volume (domain n s)
def applyRow (F : State → ℝ≥0∞) (s : State) : ℝ≥0∞ :=
  ∫⁻ u : C, if live s (rep u) then F (step s (rep u)) else 0

lemma fold_preserving (n : ℕ) (s : State) (w : ℝ) :
    MeasurePreserving (foldTail (d:=n) s w) := by
  unfold foldTail
  by_cases h : hi s w
  · simp only [ite_eq_left h]
    exact (measurePreserving_add_left volume (τ n)).comp
      (measurePreserving_zsmul volume (show (-2:ℤ) ≠ 0 by decide))
  · simp only [ite_eq_right h]
    exact MeasurePreserving.id volume

lemma fibres {n : ℕ} (A : Set (Torus (n+1))) (ha : MeasurableSet A) :
    volume A = ∫⁻ u : C, volume {v : Torus n | Fin.cons u v ∈ A} := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => C) 0
  have hp : MeasurePreserving e.symm := (volume_preserving_piFinSuccAbove
    (fun _ : Fin (n+1) => C) 0).symm
  rw [← hp.measure_preimage ha.nullMeasurableSet, volume_eq_prod,
    Measure.prod_apply (ha.preimage e.symm.measurable)]
  refine lintegral_congr fun u => ?_
  congr 1
  ext v
  have eq : e.symm (u,v) = Fin.cons u v := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext i <;> simp [e,MeasurableEquiv.piFinSuccAbove]
  change e.symm (u,v) ∈ A ↔ _
  rw [eq]
  rfl

theorem mass_succ (n : ℕ) (s : State) : mass (n+1) s = applyRow (mass n) s := by
  rw [mass, fibres _ (measurable_dom _ _), applyRow]
  refine lintegral_congr fun u => ?_
  have er (v : Torus (n+1)) : rest (Fin.cons u v) = v := by
    ext i; simp [rest]
  have ef (v : Torus (n+1)) : front (Fin.cons u v) = rep u := by simp [front]
  simp only [domain,mem_ofPred_eq,tailAt,nextAt,ef,er]
  by_cases h : live s (rep u)
  · simp only [h,true_and,ite_true]
    exact (fold_preserving (n+1) s (rep u)).measure_preimage (measurable_dom n _).nullMeasurableSet
  · simp [h]

theorem mass_seed (s : State) : mass 0 s = ENNReal.ofReal (1/7) := by
  have hp : MeasurePreserving rep volume (volume.restrict (Ioc (-1/8) (-1/8+1))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc 1)
  have sub : Ioo (0:ℝ) (1/7) ⊆ Ioc (-1/8) (-1/8+1) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have h : volume seed = ENNReal.ofReal (1/7) := by
    change volume (rep ⁻¹' Ioo 0 (1/7)) = _
    rw [hp.measure_preimage measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr sub,Real.volume_Ioo,sub_zero]
  rw [mass, fibres _ (measurable_dom _ _)]
  simp only [domain,mem_ofPred_eq,Fin.cons_zero]
  calc
    _ = ∫⁻ u : C, seed.indicator (fun _ => (1:ℝ≥0∞)) u := by
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ seed
      · simp [hu,volume_pi]
      · simp [hu]
    _ = _ := by rw [lintegral_indicator (show MeasurableSet seed from rep_meas measurableSet_Ioo)]; simp [h]

#print axioms mass_succ
#print axioms mass_seed
end
end ScaledGW
