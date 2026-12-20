-- SPDX-License-Identifier: Apache-2.0
import TraceBase
open MeasureTheory Set Filter Topology GreenWolfMeasure
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ScaledGW
noncomputable section
variable {d L : ℕ} {A : Set (Torus d)} {w : Row d} {b : Tag d}
def wt (L : ℕ) : ℝ := 2 + 2*(L:ℝ)^2

lemma cost_near (ht : Trace A L w b)
    (i : Fin d) (hw : ContinuousOn (w i) A) (hb : ContinuousOn (b i) A)
    (t : Triple A) (h : PrefixEq w i (X t) (Y t) (Z t)) :
    ∀ᶠ u : Triple A in 𝓝 t,
      cost L w i u ≤ wt L * energy (fun z => (w i z)^2) u := by
  have hx := hw.comp_continuous (Xc (A := A)) Xmem
  have hy := hw.comp_continuous (Yc (A := A)) Ymem
  have hz := hw.comp_continuous (Zc (A := A)) Zmem
  have hc : Continuous (fun u : Triple A => w i (X u) + w i (Z u) - 2 * w i (Y u)) :=
    (hx.add hz).sub (continuous_const.mul hy)
  obtain ⟨ex,ez,hlo,hhi⟩ := ht.aligned i _ (Xmem t) _ (Ymem t) _ (Zmem t) (AP t) h
  have h1 := local_eq (hb.comp_continuous (Xc (A := A)) Xmem) t
  have h2 := local_eq (hb.comp_continuous (Yc (A := A)) Ymem) t
  have h3 := local_eq (hb.comp_continuous (Zc (A := A)) Zmem) t
  have h4 := (hc.tendsto t).eventually (lt_mem_nhds hlo)
  have h5 := (hc.tendsto t).eventually (gt_mem_nhds hhi)
  filter_upwards [h1,h2,h3,h4,h5] with u hu hv hs hl hh
  obtain ⟨⟨k,hk⟩,hq⟩ := ht.lifted i _ (Xmem u) _ (Ymem u) _ (Zmem u) (AP u)
    (hu.trans (ex.trans hv.symm)) (hs.trans (ez.trans hv.symm))
  have kl : (-1 : ℤ) < k := by
    have hv : (-1 : ℝ) < (k:ℝ) := by rw [← hk]; exact hl
    exact_mod_cast hv
  have ku : k < (2 : ℤ) := by
    have hv : (k:ℝ) < 2 := by rw [← hk]; exact hh
    exact_mod_cast hv
  have kv : k = 0 ∨ k = 1 := by omega
  refine good_row _ _ _ _ (L:ℝ) (ht.lo i _ (Ymem u)) ?_ hq
  unfold X Y Z at hk
  rw [hk]
  rcases kv with rfl|rfl <;> norm_num

/-- A prefix potential controls all previously treated lifted rows at once.
Increasing the old coefficient pays for adverse rows away from its zero set. -/
theorem prefix_potential (ht : Trace A L w b) (ha : IsCompact A)
    (hw : ∀ i, ContinuousOn (w i) A) (hb : ∀ i, ContinuousOn (b i) A)
    (n : ℕ) (hn : n ≤ d) :
    ∃ p : Torus d → ℝ, Measurable p ∧ ContinuousOn p A ∧
      (∀ x, 0 ≤ p x) ∧ (∀ t : Triple A, 0 ≤ energy p t) ∧
      (∀ t : Triple A, ∀ i : Fin d, i.val < n → cost L w i t ≤ energy p t) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, measurable_const, continuousOn_const, fun _ => le_rfl,
      fun t => ?_,fun _ _ h => by omega⟩
    simp [energy]
  | succ n ih =>
    let i : Fin d := ⟨n,by omega⟩
    obtain ⟨p,hmp,hcp,hp,hpos,hpre⟩ := ih (by omega)
    let : CompactSpace (Triple A) := isCompact_iff_compactSpace.mp (ap_compact ha)
    let v := fun x => (w i x)^2
    have hvc : ContinuousOn v A := (hw i).pow 2
    let g := fun t : Triple A => cost L w i t - wt L * energy v t
    have hgc : Continuous g :=
      (continuous_cost i (hw i)).sub (continuous_const.mul (continuous_energy hvc))
    have hnear : ∀ t : Triple A, energy p t = 0 → ∀ᶠ u in 𝓝 t, g u ≤ 0 := by
      intro t he
      have hprefix : PrefixEq w i (X t) (Y t) (Z t) := by
        intro j hj
        have h := hpre t j hj
        rw [he] at h
        change (w j (X t)-w j (Y t))^2 + (w j (Z t)-w j (Y t))^2 +
          ‖L • (Z t j - X t j)‖^2 ≤ 0 at h
        have h1 := sq_nonneg (w j (X t)-w j (Y t))
        have h2 := sq_nonneg (w j (Z t)-w j (Y t))
        have h3 := sq_nonneg ‖L • (Z t j-X t j)‖
        constructor
        · apply sub_eq_zero.mp
          nlinarith
        · apply sub_eq_zero.mp
          nlinarith
      exact (cost_near ht i (hw i) (hb i) t hprefix).mono (fun _ h => sub_nonpos.mpr h)
    obtain ⟨c,hc,hadj⟩ := compact_absorb _ _ (continuous_energy hcp) hgc hpos hnear
    let q := fun x => (1+c)*p x + wt L * v x
    have hwt : 0 < wt L := by unfold wt; positivity
    have hdiff (t : Triple A) : energy p t + cost L w i t ≤ energy q t := by
      have h := hadj t
      dsimp only [g,energy,q] at h ⊢
      linarith only [h]
    have hmono (t : Triple A) : energy p t ≤ energy q t :=
      (le_add_of_nonneg_right (show 0 ≤ cost L w i t by unfold cost; positivity)).trans (hdiff t)
    refine ⟨q, (measurable_const.mul hmp).add (measurable_const.mul ((ht.rows i).pow_const 2)),
      (continuousOn_const.mul hcp).add (continuousOn_const.mul hvc),
      fun x => add_nonneg (mul_nonneg (by linarith) (hp x)) (mul_nonneg hwt.le (sq_nonneg _)),
      fun t => (hpos t).trans (hmono t), ?_⟩
    intro t j hj
    by_cases hji : j = i
    · subst j
      exact (le_add_of_nonneg_left (hpos t)).trans (hdiff t)
    · have hj' : j.val ≠ n := fun h => hji (Fin.ext h)
      exact (hpre t j (by omega)).trans (hmono t)

#print axioms prefix_potential
end
end ScaledGW
