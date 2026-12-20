-- SPDX-License-Identifier: Apache-2.0
import Trim
open MeasureTheory Set Filter Topology GreenWolfMeasure
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ScaledGW
noncomputable section
abbrev C := AddCircle (1 : ℝ)

abbrev State := ℝ × ℝ × ℝ × ℝ
def Zs (s : State) := s.1
def sig (s : State) := s.2.1
def mark (s : State) := s.2.2.1
def mem (s : State) := s.2.2.2
def Xs (s : State) := Zs s - sig s * mark s
def B : ℝ := 2048 / 1725
def g : ℝ := B - 9216 / 6793
def κ : ℝ := 7 / 1000
def T : ℝ := 37 / 3450
def δ (t : ℝ) := if 0 < t then 27/12500 * (1-t/T) else 0
def surplus (s : State) := (B * mark s + 2 * δ (mark s)) * (sig s + 3*Xs s)
def eff (s : State) := B * Zs s - surplus s
def floorW (s : State) :=
  max ((mem s - g * sig s * mark s)/2) ((min T (eff s - 1/2) - g * Zs s)/2)
def capW (s : State) := min (floorW s + 3/4) (1/2 + (eff s - g * Zs s)/2)
def out (s : State) := max 0 (min T (eff s - 1/2))
def live (s : State) (w : ℝ) := floorW s < w ∧ w < capW s ∧ w ≠ floorW s + 1/2
def hi (s : State) (w : ℝ) := floorW s + 1/2 < w
instance decHi (s : State) (w : ℝ) : Decidable (hi s w) := by unfold hi; infer_instance
def mNext (s : State) := if 0 < out s then
  max (-κ * Xs s) (-(9/10000) * (1 - out s / T)) else -κ * Xs s
def lowZ (s : State) (w : ℝ) := g * Zs s + 2*w - 1/3
def highZ (s : State) (w : ℝ) := -2*g * Zs s + 8/3 - 4*w
def step (s : State) (w : ℝ) : State := if hi s w then
  (highZ s w, -2, out s, -2 * mNext s) else
  (lowZ s w, 1, out s, mNext s)

structure Balanced (a b c : State) : Prop where
  sumZ : Zs a + Zs b + Zs c = 0
  sumH : 0 ≤ mem a + mem b + mem c
  sumT : 0 ≤ sig a * mark a + sig b * mark b + sig c * mark c
  sumS : 0 ≤ surplus a + surplus b + surplus c

theorem carry (s : State) {u v w : ℝ} (hu : live s u) (hv : live s v)
    (hw : live s w) (he : u + w - 2*v = -1) :
    ¬hi s u ∧ hi s v ∧ ¬hi s w ∧ Balanced (step s u) (step s v) (step s w) := by
  have hb := lt_of_lt_of_le hv.2.1 (min_le_left _ _)
  have h1 : ¬hi s u := by unfold hi; linarith only [hb,hw.1,he]
  have h2 : hi s v := by unfold hi; linarith only [hu.1,hw.1,he]
  have h3 : ¬hi s w := by unfold hi; linarith only [hb,hu.1,he]
  refine ⟨h1,h2,h3,?_⟩
  simp only [step,ite_eq_right h1,ite_eq_right h3,ite_eq_left h2]
  have hz : lowZ s u + highZ s v + lowZ s w = 0 := by
    unfold lowZ highZ
    linarith only [he]
  constructor
  · exact hz
  · dsimp [mem]; linarith
  · dsimp [sig,mark]; linarith
  · dsimp [surplus,mark,sig,Xs,Zs]
    rw [show lowZ s w = -(lowZ s u + highZ s v) by linarith]
    exact le_of_eq (by ring)

lemma low_surplus (s : State) (w : ℝ) (hw : live s w) (h : ¬hi s w) :
    0 ≤ surplus (step s w) := by
  simp only [step, ite_eq_right h]
  dsimp only [surplus,mark,sig,Xs,Zs]
  by_cases ho : 0 < out s
  · have hT : out s ≤ T := max_le (by norm_num [T]) (min_le_left _ _)
    have hd : 0 ≤ δ (out s) := by
      rw [δ,ite_eq_left ho]
      have ht : 0 < T := by norm_num [T]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by simpa using hT)))
    have hB : 0 < B := by norm_num [B]
    refine mul_nonneg (by positivity) ?_
    have hf := lt_of_le_of_lt (le_max_right _ _) hw.1
    have he : out s = min T (eff s - 1/2) := by
      unfold out at ho ⊢
      exact max_eq_right (by exact le_of_lt ((lt_max_iff.mp ho).resolve_left (lt_irrefl _)))
    unfold lowZ
    rw [he]
    linarith only [hf]
  · have he : out s = 0 := le_antisymm (not_lt.mp ho) (le_max_left _ _)
    simp [he,δ]

theorem balanced_row {a b c : State} (h : Balanced a b c) {u v w : ℝ}
    (hu : live a u) (hv : live b v) (hw : live c w) :
    0 < u + v + w ∧ u + v + w < 3/2 ∧
    (u + v + w = 1/2 → ¬hi a u ∧ ¬hi b v ∧ ¬hi c w ∧
      Balanced (step a u) (step b v) (step c w)) := by
  have hg : g < 0 := by norm_num [g,B]
  have hf : 0 ≤ floorW a + floorW b + floorW c := by
    have H (s : State) : (mem s - g * sig s * mark s)/2 ≤ floorW s := le_max_left _ _
    linarith only [H a,H b,H c,h.sumH,mul_nonpos_of_nonpos_of_nonneg hg.le h.sumT]
  refine ⟨by linarith only [hu.1,hv.1,hw.1,hf], ?_, ?_⟩
  · have H (s : State) : capW s ≤ 1/2 + (B * Zs s - surplus s - g * Zs s)/2 :=
      min_le_right _ _
    linarith only [hu.2.1,hv.2.1,hw.2.1,H a,H b,H c,h.sumS,
      congrArg (fun x => B*x) h.sumZ,congrArg (fun x => g*x) h.sumZ]
  intro he
  have h1 : ¬hi a u := by unfold hi; linarith only [he,hv.1,hw.1,hf]
  have h2 : ¬hi b v := by unfold hi; linarith only [he,hu.1,hw.1,hf]
  have h3 : ¬hi c w := by unfold hi; linarith only [he,hv.1,hu.1,hf]
  refine ⟨h1,h2,h3,?_,?_,?_,add_nonneg (add_nonneg (low_surplus a u hu h1)
    (low_surplus b v hv h2)) (low_surplus c w hw h3)⟩
  · simp only [step,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,Zs,lowZ]
    have hl := congrArg (fun x => g*x) h.sumZ
    unfold Zs at hl
    linarith only [hl,he]
  · simp only [step,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,mem]
    have H (s : State) : -κ * Xs s ≤ mNext s := by
      unfold mNext
      split
      · exact le_max_left _ _
      · exact le_rfl
    have hx : Xs a + Xs b + Xs c ≤ 0 := by unfold Xs; linarith only [h.sumT,h.sumZ]
    linarith only [H a,H b,H c,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ κ by norm_num [κ]) hx]
  · simp only [step,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,sig,mark,one_mul]
    exact add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)

#print axioms carry
#print axioms balanced_row
end
end ScaledGW
