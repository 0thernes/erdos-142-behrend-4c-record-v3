-- SPDX-License-Identifier: Apache-2.0
import Trace
import Dilation
import Mathlib.MeasureTheory.Measure.Regular
open MeasureTheory Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ScaledGW
noncomputable section

variable {d L : ℕ} {A : Set (Torus d)} {w : Row d} {b : Tag d}

/-- A single compact part makes all rows and labels continuous simultaneously.
Push the finite measure onto their graph and use the first projection. -/
theorem trim {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [T2Space E] [LocallyCompactSpace E]
    {f : Torus d → E} (hf : Measurable f) (ha : MeasurableSet A)
    {r : ℝ≥0∞} (hr : r < volume A) :
    ∃ K ⊆ A, IsCompact K ∧ r < volume K ∧ ContinuousOn f K := by
  let F : Torus d → Torus d × E := fun x => (x, f x)
  let G : Set (Torus d × E) := {p | p.1 ∈ A ∧ f p.1 = p.2}
  have hF : Measurable F := measurable_id.prodMk hf
  have hG : MeasurableSet G :=
    (ha.preimage measurable_fst).inter (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
  have hr' : r < (volume.map F) G := by
    rw [Measure.map_apply hF hG]
    have heq : F ⁻¹' G = A := by ext x; simp [F,G]
    rwa [heq]
  obtain ⟨S,hS,hc,hl⟩ := hG.exists_lt_isCompact hr'
  let K := Prod.fst '' S
  have hK : K ⊆ A := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hS hp).1
  have hp : K = F ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨p,hs,rfl⟩
      change (p.1, f p.1) ∈ S
      rwa [(hS hs).2, Prod.mk.eta]
    · intro hx
      exact ⟨F x,hx,rfl⟩
  rw [Measure.map_apply hF hc.measurableSet, ← hp] at hl
  refine ⟨K,hK,hc.image continuous_fst,hl,?_⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let P : S → Torus d := fun u => u.val.1
  have hinj : Function.Injective P := by
    intro u v he
    apply Subtype.ext
    refine Prod.ext he ?_
    exact (hS u.property).2.symm.trans ((congrArg f he).trans (hS v.property).2)
  have he : IsClosedEmbedding P := continuous_subtype_val.fst.isClosedEmbedding hinj
  let J : K → S := fun x => ⟨F x, (show x.val ∈ F ⁻¹' S from hp ▸ x.property)⟩
  have hj : Continuous J := he.isEmbedding.continuous_iff.mpr continuous_subtype_val
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hj).snd

theorem Trace.restrict {K : Set (Torus d)} (ht : Trace A L w b) (h : K ⊆ A) :
    Trace K L w b where
  rows := ht.rows
  labels := ht.labels
  lo i x hx := ht.lo i x (h hx)
  aligned i x hx y hy z hz := ht.aligned i x (h hx) y (h hy) z (h hz)
  lifted i x hx y hy z hz := ht.lifted i x (h hx) y (h hy) z (h hz)

theorem trace_block {ρ m : ℝ} (hL : 0 < L) (ht : Trace A L w b) (ha : MeasurableSet A)
    (hm : 0 < m * ρ^d) (hv : m * ρ^d < (volume A).toReal) (hv1 : (volume A).toReal < 1) :
    TowerBlock ρ m d := by
  let f := fun x => (fun i => w i x, fun i => b i x)
  have hf : Measurable f := (Measurable.of_eval ht.rows).prodMk (Measurable.of_eval ht.labels)
  obtain ⟨K,hK,hc,hl,hfK⟩ := trim hf ha ((ENNReal.ofReal_lt_iff_lt_toReal hm.le
    (measure_ne_top volume A)).mpr hv)
  have hl' := (ENNReal.ofReal_lt_iff_lt_toReal hm.le (measure_ne_top volume K)).mp hl
  have hn : K.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,measure_empty,ENNReal.toReal_zero] at hl'
    exact (hm.trans hl').false
  obtain ⟨p,hmp,hcp,hp,_,hcost⟩ := prefix_potential (ht.restrict hK) hc
    (continuousOn_pi.mp hfK.fst) (continuousOn_pi.mp hfK.snd) d le_rfl
  obtain ⟨u,_,hu⟩ := hc.exists_isMaxOn hn hcp
  refine ⟨K,p,p u,L,hL,hc.measurableSet,hmp,hp _,fun x hx => ⟨hp _,hu hx⟩,
    ?_,hl'.le, (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hK)).trans_lt hv1⟩
  intro x hx y hy z hz he
  let t : Triple K := ⟨(x,y,z),hx,hy,hz,he⟩
  have hsq : ‖L • (z - x)‖ ≤ Real.sqrt (energy p t) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    simp only [Pi.smul_apply, Pi.sub_apply]
    apply Real.le_sqrt_of_sq_le
    exact (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hcost t i i.isLt)
  have hen : 0 ≤ energy p t := by
    unfold energy
    by_cases h : d = 0
    · have heq : x = y := funext fun i => by have hs := i.isLt; omega
      have heq' : z = y := funext fun i => by have hs := i.isLt; omega
      change 0 ≤ p x + p z - 2*p y
      rw [heq,heq']
      linarith
    · let i : Fin d := ⟨0, by omega⟩
      exact (show 0 ≤ cost L w i t by unfold cost; positivity).trans (hcost t i i.isLt)
  have h := pow_le_pow_left₀ (norm_nonneg _) hsq 2
  rw [Real.sq_sqrt hen] at h
  change ‖L • (z - x)‖ ^ 2 ≤ p x + p z - 2*p y at h
  linarith
#print axioms trace_block
end
end ScaledGW
