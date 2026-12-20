-- SPDX-License-Identifier: Apache-2.0
-- Adapted from GreenWolfTorus, GreenWolfProduct, GreenWolfAsymptotic, TowerLimit.
-- The norm is measured after an arbitrary positive natural dilation.
import GreenWolfAsymptotic
set_option autoImplicit false
set_option maxHeartbeats 1400000
open MeasureTheory MeasureTheory.Measure Set Filter GreenWolfMeasure
open scoped ENNReal
namespace ScaledGW
noncomputable section
theorem shell_transfer (L : ℕ) (hL : 0 < L) {G : Type} [NormedAddCommGroup G] [MeasureSpace G]
    [BorelSpace G] [CompactSpace G] [DivisibleBy G ℤ] [IsAddHaarMeasure (volume : Measure G)]
    (huniv : volume (univ : Set G) = 1) (N : ℕ) {A : Set G}
    (hA : MeasurableSet A) {p : G → ℝ} (hp : Measurable p)
    {k : ℕ} (hk : 0 < k) {w δ slack : ℝ} (_hw : 0 < w) (hδ : 0 ≤ δ)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x < (k : ℝ) * w)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖L • (z-x)‖ ^ 2 ≤ p x + p z + slack)
    (hscale : 2*w + slack ≤ δ^2)
    (small : (((N - 1) / 2 : ℕ) : ℝ≥0∞) * volume (Metric.closedBall (0 : G) δ) < 1) :
    ∃ S, Admissible N S ∧ (N : ℝ≥0∞) * volume A ≤ (k : ℝ≥0∞) * S.length := by
  let B : Fin k → Set G := fun j =>
    A ∩ p ⁻¹' Ico ((j.val : ℝ)*w) (((j.val : ℝ)+1)*w)
  have hcover : A ⊆ ⋃ j, B j := by
    intro x hx
    obtain ⟨j,hj⟩ := slice_index (hbound x hx).1 (hbound x hx).2
    exact mem_iUnion.mpr ⟨j,hx,hj⟩
  have ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => volume (B i)) ne
  have hmass : volume A ≤ (k : ℝ≥0∞) * volume (B j) := by
    apply (measure_mono hcover).trans
    apply (measure_iUnion_fintype_le volume B).trans
    simpa only [Finset.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun i => volume (B i)) (volume (B j)) hj
  have hB : MeasurableSet (B j) := hA.inter (measurableSet_Ico.preimage hp)
  have hrob : ∀ x ∈ B j, ∀ y ∈ B j, ∀ z ∈ B j, x+z = y+y → ‖L • (z-x)‖ ≤ δ := by
    rintro x ⟨hx,_,hx'⟩ y ⟨hy,hy',_⟩ z ⟨hz,_,hz'⟩ hm
    have hc := hconv x hx y hy z hz hm
    have sq : ‖L • (z-x)‖ ^ 2 ≤ δ^2 := by linarith
    nlinarith
  have hm : MeasurePreserving (fun x : G => L • x) volume volume := by
    simpa only [natCast_zsmul] using measurePreserving_zsmul
      (volume : Measure G) (show (L : ℤ) ≠ 0 by omega)
  have hc : MeasurableSet (Metric.closedBall (0 : G) δ) := Metric.isClosed_closedBall.measurableSet
  obtain ⟨S,hS,hcard⟩ := haar_transfer volume N
    (D := (fun x : G => L • x) ⁻¹' (Metric.closedBall (0 : G) δ))
    hB (hc.preimage hm.measurable)
    (by simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hrob)
    (by rwa [hm.measure_preimage hc.nullMeasurableSet,huniv])
  rw [huniv, mul_one] at hcard
  refine ⟨S,hS,?_⟩
  calc
    _ ≤ (N : ℝ≥0∞) * ((k : ℝ≥0∞) * volume (B j)) :=
        mul_le_mul_of_nonneg_left hmass zero_le
    _ = (k : ℝ≥0∞) * ((N : ℝ≥0∞) * volume (B j)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard zero_le


set_option synthInstance.maxSize 2048 in
theorem product_transfer (L : ℕ) (hL : 0 < L) {d k : ℕ} (N : ℕ) {A : Set (Torus d)}
    (hA : MeasurableSet A) {p : Torus d → ℝ} (hp : Measurable p)
    {m : ℕ} (hm : 0 < m) {w δ K slack : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ K)
    (hbudget : (k : ℝ)*K < (m : ℝ)*w)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖L • (z-x)‖ ^ 2 ≤ p x + p z + slack)
    (hscale : 2*w + (k : ℝ)*slack ≤ δ^2)
    (small : (((N - 1) / 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (min 1 (2 * δ))) ^ (k*d) < 1) :
    ∃ S, Admissible N S ∧ (N : ℝ≥0∞) * volume A ^ k ≤ (m : ℝ≥0∞) * S.length := by
  let B := Set.pi (univ : Set (Fin k)) (fun _ => A)
  let q : (Fin k → Torus d) → ℝ := fun x => ∑ i, p (x i)
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun _ => hA)
  have hq : Measurable q := by
    exact Finset.measurable_fun_sum (f := fun (i : Fin k) (x : Fin k → Torus d) => p (x i)) Finset.univ fun i _ => hp.comp (measurable_pi_apply i)
  have hb (x) (hx : x ∈ B) : 0 ≤ q x ∧ q x < (m : ℝ)*w := by
    constructor
    · exact Finset.sum_nonneg fun i _ => (hbound _ (hx i (mem_univ i))).1
    · refine lt_of_le_of_lt ?_ hbudget
      simpa only [Finset.card_fin,nsmul_eq_mul,q] using Finset.sum_le_card_nsmul
        Finset.univ (fun i => p (x i)) K (fun i _ => (hbound _ (hx i (mem_univ i))).2)
  have hc : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z = y+y →
      2*q y + ‖L • (z-x)‖^2 ≤ q x + q z + (k : ℝ)*slack := by
    intro x hx y hy z hz he
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      hconv _ (hx i (mem_univ i)) _ (hy i (mem_univ i)) _ (hz i (mem_univ i))
        (congrFun he i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    apply le_trans _ hsum
    refine add_le_add le_rfl ?_
    have hnorm : ‖L • (z-x)‖ ≤ Real.sqrt (∑ i, ‖L • (z i - x i)‖ ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      simp only [Pi.smul_apply, Pi.sub_apply]
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (f := fun j => ‖L • (z j - x j)‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)).mp hnorm
  have hv : volume (univ : Set (Fin k → Torus d)) = 1 := by
    have ht : volume (univ : Set (Torus d)) = 1 := by
      rw [volume_pi, Measure.pi_univ]
      simp [AddCircle.measure_univ]
    rw [volume_pi, Measure.pi_univ]
    simp only [ht, Finset.prod_const_one]
  have hsmall : (((N-1)/2 : ℕ) : ℝ≥0∞) *
      volume (Metric.closedBall (0 : Fin k → Torus d) δ) < 1 := by
    rw [volume_pi_closedBall _ hδ]
    simpa only [Pi.zero_apply, box_volume hδ, Finset.prod_const, Finset.card_fin,
        ← pow_mul, Nat.mul_comm d k] using small
  let _ : IsAddHaarMeasure (volume : Measure (Torus d)) := inferInstance
  let _ : SigmaFinite (volume : Measure (Torus d)) := inferInstance
  have h := shell_transfer L hL (G := Fin k → Torus d) hv N hB hq hm hw hδ hb hc hscale hsmall
  simpa only [B, volume_pi_pi, Finset.prod_const, Finset.card_fin] using h

#print axioms product_transfer

/-- A concrete choice of parameters for a block of dimension d, repeated k times.
The positive endpoint margin uses floor((N−1)/2) < N. -/
theorem finite_bound (L : ℕ) (hL : 0 < L) {d : ℕ} {A : Set (Torus d)}
    (hA : MeasurableSet A) {p : Torus d → ℝ} (hp : Measurable p)
    {K : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ K)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖L • (z-x)‖ ^ 2 ≤ p x + p z)
    (N k : ℕ) (hN : 2 ≤ N) (hk : 1 ≤ k) :
    ∃ S, Admissible N S ∧ (N : ℝ) * (volume A).toReal^k *
        Real.exp (-2 * Real.log N / (k * (d : ℝ))) /
        (16 * (2 * (k : ℝ) * K + 1)) ≤ (S.length : ℝ) := by
  let t := - Real.log N / (k * (d : ℝ))
  let a := Real.exp t
  let δ := a / 4
  let w := δ^2 / 2
  let m := ⌊(k : ℝ)*K/w⌋₊ + 1
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hkd : 0 < (k : ℝ) * d := by positivity
  have ha : 0 < a := Real.exp_pos _
  have ha' : a ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.log_nonneg hn')) hkd.le)
  have hδ : 0 < δ := by unfold δ; positivity
  have hw : 0 < w := by unfold w; positivity
  have hpow : a ^ (k*d) = (N : ℝ)⁻¹ := by
    rw [show a = Real.exp t from rfl, ← Real.exp_nat_mul, Nat.cast_mul]
    have ht : (k : ℝ)*d*t = -Real.log N := by unfold t; field_simp
    rw [ht, Real.exp_neg, Real.exp_log hn]
  have hs : (((N - 1) / 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (min 1 (2 * δ))) ^ (k*d) < 1 := by
    have hne : ((((N - 1) / 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (min 1 (2 * δ))) ^ (k*d)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    apply (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).mp
    rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity)]
    have hq : (((N-1)/2 : ℕ) : ℝ) < N := by
      exact_mod_cast (show (N-1)/2 < N by omega)
    have hrad : min 1 (2 * δ) ≤ a := (min_le_right _ _).trans (by unfold δ; linarith)
    calc
      _ ≤ (((N-1)/2 : ℕ) : ℝ) * a^(k*d) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad _) (by positivity)
      _ < (N : ℝ) * a^(k*d) := mul_lt_mul_of_pos_right hq (by positivity)
      _ = 1 := by rw [hpow, mul_inv_cancel₀ hn.ne']
  have hm : 0 < m := Nat.succ_pos _
  have hbudget : (k : ℝ)*K < (m : ℝ)*w := by
    apply (div_lt_iff₀ hw).mp
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((k : ℝ)*K/w)
  obtain ⟨S,hS,hsize⟩ := product_transfer L hL (k := k) (slack := 0) N hA hp hm hw hδ.le
    hbound hbudget (by simpa using hconv) (by unfold w; linarith) hs
  have hcard : (N : ℝ) * (volume A).toReal ^ k ≤ (m : ℝ) * S.length := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) hsize
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow] using h
  have hm' : (m : ℝ) * w ≤ (k : ℝ) * K + w := by
    have h := (le_div_iff₀ hw).mp (Nat.floor_le (show 0 ≤ (k : ℝ)*K/w by positivity))
    simp only [m, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add_left h _
  have hm'' : (m : ℝ) * a^2 ≤ 16 * (2 * (k : ℝ) * K + 1) := by
    unfold w δ at hm'
    have hsq : a^2 ≤ 1 := by nlinarith
    linarith
  have he : Real.exp (-2 * Real.log N / (k * (d : ℝ))) = a^2 := by
    have h : -2 * Real.log N / (k * (d : ℝ)) = 2*t := by unfold t; ring
    rw [h, two_mul, Real.exp_add, pow_two]
  refine ⟨S,hS,?_⟩
  rw [he]
  apply (div_le_iff₀ (by positivity : 0 < 16 * (2 * (k : ℝ) * K + 1))).mpr
  calc
    _ ≤ (m : ℝ) * S.length * a^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = (S.length : ℝ) * ((m : ℝ) * a^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm'' (by positivity)

#print axioms finite_bound

theorem asymptotic_r3 (L : ℕ) (hL : 0 < L) {d : ℕ} {A : Set (Torus d)}
    (hA : MeasurableSet A) {p : Torus d → ℝ} (hp : Measurable p)
    {K C : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ K)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖L • (z-x)‖ ^ 2 ≤ p x + p z)
    (hv : 0 < (volume A).toReal) (hv1 : (volume A).toReal < 1)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / (volume A).toReal) / d) < C) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ r3 N := by
  apply Behrend.asymptotic hv hv1 hd hK _ hC
  intro N k hN hk
  obtain ⟨S,hS,hsize⟩ := finite_bound L hL hA hp hd hK hbound hconv N k hN hk
  exact hsize.trans (le_r3 hS)

/-- A conventional set-based form, with no auxiliary extremal function. -/
theorem asymptotic_interval (L : ℕ) (hL : 0 < L) {d : ℕ} {A : Set (Torus d)}
    (hA : MeasurableSet A) {p : Torus d → ℝ} (hp : Measurable p)
    {K C : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ K)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖L • (z-x)‖ ^ 2 ≤ p x + p z)
    (hv : 0 < (volume A).toReal) (hv1 : (volume A).toReal < 1)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / (volume A).toReal) / d) < C) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2*y → x = z) ∧
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ S.card := by
  apply (asymptotic_r3 L hL hA hp hd hK hbound hconv hv hv1 hC).mono
  intro N hN
  obtain ⟨T,hT,he⟩ := r3_attained N
  refine ⟨T.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_range.mpr (hT.2.1 x (List.mem_toFinset.mp hx))
  · simp only [List.mem_toFinset]
    intro x hx y hy z hz h
    rcases lt_trichotomy x z with hlt | heq | hgt
    · have hj : x + (y-x) ∈ T := by rwa [show x + (y-x) = y by omega]
      have hk : x + (y-x) + (y-x) ∈ T := by rwa [show x + (y-x) + (y-x) = z by omega]
      exact (hT.2.2 x (y-x) (by omega) hx hj hk).elim
    · exact heq
    · have hj : z + (y-z) ∈ T := by rwa [show z + (y-z) = y by omega]
      have hk : z + (y-z) + (y-z) ∈ T := by rwa [show z + (y-z) + (y-z) = x by omega]
      exact (hT.2.2 z (y-z) (by omega) hz hj hk).elim
  · rw [List.toFinset_card_of_nodup hT.1, ← he]
    exact hN

#print axioms asymptotic_r3
#print axioms asymptotic_interval

def TowerBlock (ρ m : ℝ) (d : ℕ) : Prop :=
  ∃ (A : Set (Torus d)) (p : Torus d → ℝ) (K : ℝ) (L : ℕ), 0 < L ∧
    MeasurableSet A ∧ Measurable p ∧ 0 ≤ K ∧
    (∀ x ∈ A, 0 ≤ p x ∧ p x ≤ K) ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y →
      2 * p y + ‖L • (z - x)‖ ^ 2 ≤ p x + p z) ∧
    m * ρ^d ≤ (volume A).toReal ∧ (volume A).toReal < 1

private theorem gap_pos {ρ C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / ρ)) < C) :
    0 < C^2 / 8 - Real.log (1 / ρ) := by
  have hL : 0 < Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hρ hρ1)
  have hs := Real.sqrt_nonneg (2 * Real.log (1 / ρ))
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.log (1 / ρ) by positivity)
  have hsum : 0 < C + 2 * Real.sqrt (2 * Real.log (1 / ρ)) := by linarith
  nlinarith only [hsq, mul_pos (sub_pos.mpr hC) hsum]

private theorem coefficient_lt {v C : ℝ} (hv : 0 < v) (hv1 : v < 1) (hc : 0 < C)
    (h : Real.log (1 / v) < C^2 / 8) :
    2 * Real.sqrt (2 * Real.log (1 / v)) < C := by
  have hL : 0 < Real.log (1 / v) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hv hv1)
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.log (1 / v) by positivity)
  nlinarith only [hsq, h, hc, Real.sqrt_nonneg (2 * Real.log (1 / v))]

/-- Arbitrarily large dimensions suffice. The threshold for the dimension is
log(1/m) / (C²/8 - log(1/ρ)), independently of the bound on the potential. -/
theorem tower_interval_frequently {ρ m C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hm : 0 < m) (hblocks : ∃ᶠ d : ℕ in atTop, TowerBlock ρ m d)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / ρ)) < C) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2*y → x = z) ∧
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ S.card := by
  let ε := C^2 / 8 - Real.log (1 / ρ)
  have he : 0 < ε := gap_pos hρ hρ1 hC
  have hc : 0 < C := lt_of_le_of_lt (by positivity) hC
  have large : ∀ᶠ d : ℕ in atTop, 0 < d ∧ Real.log (1 / m) / ε < (d : ℝ) :=
    (eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _))
  obtain ⟨d, hblock, hd, hdim⟩ := (hblocks.and_eventually large).exists
  obtain ⟨A,p,K,L,hL,hA,hp,hK,hbound,hconv,hvol,hv1⟩ := hblock
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmρ : 0 < m * ρ^d := mul_pos hm (pow_pos hρ _)
  have hv := hmρ.trans_le hvol
  apply asymptotic_interval L hL hA hp hd hK hbound hconv hv hv1
  have hlog : Real.log (1 / (volume A).toReal) ≤
      Real.log (1 / m) + d * Real.log (1 / ρ) := by
    have h := Real.log_le_log hmρ hvol
    rw [Real.log_mul hm.ne' (pow_pos hρ d).ne', Real.log_pow] at h
    simp only [one_div, Real.log_inv]
    linarith only [h]
  have hsmall : 2 * Real.log (1 / (volume A).toReal) / d < C^2 / 4 := by
    have hε := (div_lt_iff₀ he).mp hdim
    unfold ε at hε
    apply (div_lt_iff₀ hd').mpr
    linarith only [hlog, hε]
  have hnonneg : 0 ≤ Real.log (1 / (volume A).toReal) := by
    rw [one_div, Real.log_inv]
    exact (neg_pos.mpr (Real.log_neg hv hv1)).le
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.log (1 / (volume A).toReal) / d by positivity)
  nlinarith only [hsq, hsmall, hc, Real.sqrt_nonneg (2 * Real.log (1 / (volume A).toReal) / d)]

/-- The usual formulation for all sufficiently large dimensions. -/
theorem tower_interval {ρ m C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hm : 0 < m) (hblocks : ∀ᶠ d : ℕ in atTop, TowerBlock ρ m d)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / ρ)) < C) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2*y → x = z) ∧
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ S.card :=
  tower_interval_frequently hρ hρ1 hm hblocks.frequently hC

/-- Even the target rate ρ need not be attained. The prefactor m may depend
on the chosen smaller rate. -/
theorem tower_limit_interval {ρ C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hblocks : ∀ τ : ℝ, 0 < τ → τ < ρ → ∃ m : ℝ, 0 < m ∧
      ∃ᶠ d : ℕ in atTop, TowerBlock τ m d)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / ρ)) < C) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2*y → x = z) ∧
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ S.card := by
  have hc : 0 < C := lt_of_le_of_lt (by positivity) hC
  have hg := gap_pos hρ hρ1 hC
  rw [one_div, Real.log_inv] at hg
  obtain ⟨t, ht, ht'⟩ := exists_between (show -(C^2 / 8) < Real.log ρ by linarith)
  have hτ := Real.exp_pos t
  have hτρ : Real.exp t < ρ := by
    simpa only [Real.exp_log hρ] using Real.exp_lt_exp.mpr ht'
  obtain ⟨m,hm,hb⟩ := hblocks _ hτ hτρ
  have hτ1 := hτρ.trans hρ1
  apply tower_interval_frequently hτ hτ1 hm hb
  apply coefficient_lt hτ hτ1 hc
  rw [one_div, Real.log_inv, Real.log_exp]
  linarith only [ht]

#print axioms tower_interval_frequently
#print axioms tower_interval
#print axioms tower_limit_interval

end
end ScaledGW
