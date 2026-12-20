-- SPDX-License-Identifier: Apache-2.0
import Encoder
open MeasureTheory Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ScaledGW
noncomputable section


section
variable {E : Type} [MeasurableSpace E] {s : E → State} {w : E → ℝ}
lemma m_eff (hs : Measurable s) : Measurable fun u => eff (s u) := by
  have hd : Measurable fun u => δ (mark (s u)) := by
    unfold δ
    refine Measurable.ite (measurableSet_lt measurable_const hs.snd.snd.fst) ?_ measurable_const
    unfold mark
    fun_prop
  unfold eff surplus Xs
  unfold mark at hd ⊢
  unfold sig Zs
  fun_prop
lemma m_floor (hs : Measurable s) : Measurable fun u => floorW (s u) := by
  have he := m_eff hs
  unfold floorW mem sig mark Zs
  fun_prop
lemma m_hi (hs : Measurable s) (hw : Measurable w) :
    MeasurableSet {u | hi (s u) (w u)} :=
  measurableSet_lt ((m_floor hs).add measurable_const) hw
lemma m_live (hs : Measurable s) (hw : Measurable w) :
    MeasurableSet {u | live (s u) (w u)} := by
  have hc : Measurable fun u => capW (s u) := by
    have he := m_eff hs
    have hf := m_floor hs
    unfold capW Zs
    fun_prop
  exact (measurableSet_lt (m_floor hs) hw).inter ((measurableSet_lt hw hc).inter
    (measurableSet_eq_fun hw ((m_floor hs).add measurable_const)).compl)
lemma m_step (hs : Measurable s) (hw : Measurable w) :
    Measurable fun u => step (s u) (w u) := by
  have ho : Measurable fun u => out (s u) := by
    have he := m_eff hs
    unfold out
    fun_prop
  have hm : Measurable fun u => mNext (s u) := by
    unfold mNext
    refine Measurable.ite (measurableSet_lt measurable_const ho) ?_ ?_ <;>
      unfold Xs Zs sig mark <;> fun_prop
  unfold step
  refine Measurable.ite (m_hi hs hw) ?_ ?_ <;> simp only [highZ,lowZ,Zs] <;> fun_prop
variable {n : ℕ} {x : E → Torus (n+1)}
lemma m_front (hx : Measurable x) : Measurable fun u => front (x u) :=
  rep_meas.comp ((measurable_pi_apply 0).comp hx)
lemma m_tail (hs : Measurable s) (hx : Measurable x) :
    Measurable fun u => tailAt (s u) (x u) := by
  have hr : Measurable fun u => rest (x u) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hx
  unfold tailAt foldTail
  refine Measurable.ite (m_hi hs (m_front hx)) ?_ hr
  fun_prop
theorem m_domain (n : ℕ) (s : E → State) (x : E → Torus (n+1)) (hs : Measurable s)
    (hx : Measurable x) : MeasurableSet {u | x u ∈ domain n (s u)} := by
  induction n generalizing s with
  | zero =>
    simp only [domain,seed,mem_ofPred_eq]
    exact measurableSet_Ioo.preimage (m_front hx)
  | succ n ih =>
    simp only [domain,mem_ofPred_eq]
    exact (m_live hs (m_front hx)).inter (ih _ _ (m_step hs (m_front hx)) (m_tail hs hx))
theorem m_row (n : ℕ) (s : E → State) (x : E → Torus (n+1)) (hs : Measurable s)
    (hx : Measurable x) (i : Fin (n+1)) :
    (Measurable fun u => row n (s u) i (x u)) ∧ (Measurable fun u => tag n (s u) i (x u)) := by
  induction n generalizing s with
  | zero =>
    simp only [row,tag]
    exact ⟨m_front hx,measurable_const⟩
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [row,tag,Fin.cases_zero]
      exact ⟨m_front hx,measurable_const⟩
    | succ i =>
      simp only [row,tag,Fin.cases_succ]
      obtain ⟨hr,ht⟩ := ih _ _ (m_step hs (m_front hx)) (m_tail hs hx) i
      refine ⟨hr,(measurable_const.mul ht).add ?_⟩
      exact Measurable.ite (m_hi hs (m_front hx)) measurable_const measurable_const
end

theorem measurable_dom (n : ℕ) (s : State) : MeasurableSet (domain n s) :=
  m_domain n (fun _ => s) id measurable_const measurable_id

#print axioms measurable_dom
#print axioms m_row
end
end ScaledGW
