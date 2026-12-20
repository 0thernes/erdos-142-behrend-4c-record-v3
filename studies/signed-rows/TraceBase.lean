-- SPDX-License-Identifier: Apache-2.0
import GreenWolfAsymptotic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter Topology GreenWolfMeasure
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ScaledGW
noncomputable section
/-- On a compact space a nonnegative continuous old potential absorbs any
continuous new cost which is nonpositive near every zero of the old potential. -/
theorem compact_absorb {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ x, 0 ≤ f x)
    (hnear : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, g y ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, g x ≤ c * f x := by
  let S := closure {x | 0 < g x}
  have hS : IsCompact S := isClosed_closure.isCompact
  by_cases hn : S.Nonempty
  · obtain ⟨a, ha, hm⟩ := hS.exists_isMinOn hn hf.continuousOn
    obtain ⟨b, _, hM⟩ := hS.exists_isMaxOn hn hg.continuousOn
    have hfa : 0 < f a := by
      refine (h0 a).lt_of_ne (fun he => ?_)
      have h := hnear a he.symm
      obtain ⟨z,hz,hp⟩ := (mem_closure_iff_nhds.mp ha) _ h
      exact (not_lt.mpr (show g z ≤ 0 from hz)) (show 0 < g z from hp)
    let c := max 0 (g b / f a)
    have hc : 0 ≤ c := le_max_left _ _
    refine ⟨c,hc,fun x => ?_⟩
    by_cases hx : 0 < g x
    · have hx' : x ∈ S := subset_closure hx
      have hb : g b ≤ c * f a := (div_le_iff₀ hfa).mp (le_max_right _ _)
      exact (hM hx').trans (hb.trans (mul_le_mul_of_nonneg_left (hm hx') hc))
    · exact (not_lt.mp hx).trans (mul_nonneg hc (h0 x))
  · refine ⟨0,le_rfl,fun x => ?_⟩
    rw [zero_mul]
    exact not_lt.mp (fun hx => hn ⟨x,subset_closure hx⟩)

/-- A single ordinary row controls all three differences, including a doubled tail. -/
theorem good_row (x y z q L : ℝ) (hy : -(1/8 : ℝ) ≤ y)
    (h : x + z - 2*y = 0 ∨ x + z - 2*y = 1)
    (hq : q^2 ≤ L^2 * (z - x)^2) :
    (x-y)^2 + (z-y)^2 + q^2 ≤ (2 + 2*L^2) * (x^2 + z^2 - 2*y^2) := by
  have hsum : (x-y)^2 + (z-y)^2 ≤ 2*(x^2 + z^2 - 2*y^2) := by
    rcases h with h|h
    · have hz : z = 2*y - x := by linarith
      rw [hz]
      nlinarith [sq_nonneg (x-y)]
    · have hz : z = 2*y + 1 - x := by linarith
      rw [hz]
      nlinarith [sq_nonneg (x - y - 1/2)]
  have hdiff : (z-x)^2 ≤ 2*(x^2 + z^2 - 2*y^2) := by
    rcases h with h|h
    · have hz : z = 2*y - x := by linarith
      rw [hz]
      exact le_of_eq (by ring)
    · have hz : z = 2*y + 1 - x := by linarith
      rw [hz]
      linarith
  linarith only [hsum,hq,mul_le_mul_of_nonneg_left hdiff (sq_nonneg L)]

variable {d : ℕ} {A : Set (Torus d)}
abbrev Row (d : ℕ) := Fin d → Torus d → ℝ
abbrev Tag (d : ℕ) := Fin d → Torus d → ℕ
def PrefixEq (w : Row d) (i : Fin d) (x y z : Torus d) : Prop :=
  ∀ j, j < i → w j x = w j y ∧ w j z = w j y

/-- A row encoding before trimming. The tag can encode the common preceding
sequence of branch choices. L is a simultaneous multiple of all tail dilations. -/
structure Trace (A : Set (Torus d)) (L : ℕ) (w : Row d) (b : Tag d) : Prop where
  rows : ∀ i, Measurable (w i)
  labels : ∀ i, Measurable (b i)
  lo : ∀ i, ∀ x ∈ A, -(1/8 : ℝ) ≤ w i x
  aligned : ∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y →
    PrefixEq w i x y z → b i x = b i y ∧ b i z = b i y ∧
    -1 < w i x + w i z - 2*w i y ∧ w i x + w i z - 2*w i y < 2
  lifted : ∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y →
    b i x = b i y → b i z = b i y →
    (∃ k : ℤ, w i x + w i z - 2*w i y = k) ∧
    ‖L • (z i - x i)‖^2 ≤ (L : ℝ)^2 * (w i z - w i x)^2

/-- Domain of all progressions, allowing trivial progressions too. -/
def ap (A : Set (Torus d)) : Set (Torus d × Torus d × Torus d) :=
  {t | t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 + t.2.2 = t.2.1 + t.2.1}

theorem ap_compact (hA : IsCompact A) : IsCompact (ap A) := by
  have hprod := hA.prod (hA.prod hA)
  have he : IsClosed {t : Torus d × Torus d × Torus d |
      t.1 + t.2.2 = t.2.1 + t.2.1} :=
    isClosed_eq (continuous_fst.add continuous_snd.snd)
      (continuous_snd.fst.add continuous_snd.fst)
  have h := hprod.inter_right he
  convert h using 1
  ext t
  simp only [ap, mem_ofPred_eq, mem_inter_iff, mem_prod, and_assoc]

abbrev Triple (A : Set (Torus d)) := ↥(ap A)
def energy (p : Torus d → ℝ) (t : Triple A) : ℝ :=
  p t.1.1 + p t.1.2.2 - 2*p t.1.2.1
def cost (L : ℕ) (w : Row d) (i : Fin d) (t : Triple A) : ℝ :=
  (w i t.1.1-w i t.1.2.1)^2 + (w i t.1.2.2-w i t.1.2.1)^2 +
    ‖L • (t.1.2.2 i - t.1.1 i)‖^2


variable {L : ℕ} {w : Row d} {b : Tag d}
def X (t : Triple A) := t.1.1
def Y (t : Triple A) := t.1.2.1
def Z (t : Triple A) := t.1.2.2
theorem Xc : Continuous (X (A := A)) := continuous_subtype_val.fst
theorem Yc : Continuous (Y (A := A)) := continuous_subtype_val.snd.fst
theorem Zc : Continuous (Z (A := A)) := continuous_subtype_val.snd.snd
theorem Xmem (t : Triple A) : X t ∈ A := t.2.1
theorem Ymem (t : Triple A) : Y t ∈ A := t.2.2.1
theorem Zmem (t : Triple A) : Z t ∈ A := t.2.2.2.1
theorem AP (t : Triple A) : X t + Z t = Y t + Y t := t.2.2.2.2
theorem continuous_energy {p : Torus d → ℝ} (hp : ContinuousOn p A) :
    Continuous (energy (A := A) p) :=
  ((hp.comp_continuous Xc Xmem).add (hp.comp_continuous Zc Zmem)).sub
    (continuous_const.mul (hp.comp_continuous Yc Ymem))
theorem continuous_cost (i : Fin d) (hw : ContinuousOn (w i) A) :
    Continuous (cost (A := A) L w i) := by
  have hx := hw.comp_continuous Xc Xmem
  have hy := hw.comp_continuous Yc Ymem
  have hz := hw.comp_continuous Zc Zmem
  have hh := (((continuous_apply i).comp (Zc (A := A))).sub
    ((continuous_apply i).comp (Xc (A := A)))).const_smul L
  exact (((hx.sub hy).pow 2).add ((hz.sub hy).pow 2)).add (hh.norm.pow 2)
theorem local_eq {E : Type} [TopologicalSpace E] {f : E → ℕ} (h : Continuous f) (x : E) :
    ∀ᶠ y in 𝓝 x, f y = f x :=
  (h.tendsto x).eventually (show ∀ᶠ z : ℕ in 𝓝 (f x), z = f x by simp [nhds_discrete])
#print axioms good_row
end
end ScaledGW
