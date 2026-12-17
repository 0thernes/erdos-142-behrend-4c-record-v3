import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/-! The two-branch volume obstruction and the two corrections.
All comparison hypotheses are explicit. No torus or integer theorem is assumed proved. -/
namespace Joint
noncomputable section

/-- Length of the positive part of a nonempty interval. -/
def posLen (l u : ℝ) := max 0 u - max 0 l

theorem posLen_le {l u : ℝ} (ord : l ≤ u) : posLen l u ≤ u-l := by
  unfold posLen
  rcases le_total 0 u with h | h
  · rw [max_eq_right h]
    linarith [le_max_right 0 l]
  · rw [max_eq_left h]
    linarith [le_max_left 0 l]

/-- Both intervals have length at most one. The reflected right endpoint is -2a.
For nonpositive parents only, require the direct upper endpoint ≤ 2/3+.01
and the lower endpoint of a nonempty reflected branch ≥ 2/3-.02. -/
structure Window (x : ℝ) where
  a : ℝ
  u : ℝ
  e : ℝ
  lower : -(1:ℝ)/2 ≤ a
  ord : a ≤ u
  full : u ≤ a + 1
  refl : e ≤ -2*a
  length : -2*a ≤ e+1
  directCap : x ≤ 0 → u ≤ 2/3+1/100
  reflectedCap : x ≤ 0 → e < -2*a → 2/3-2/100 ≤ e ∧ -2*a ≤ 5/6

variable {x : ℝ}
def mass (w : Window x) : ℝ := (w.u-w.a)/2 + (-2*w.a-w.e)/4
def posMass (w : Window x) : ℝ := posLen w.a w.u/2 + posLen w.e (-2*w.a)/4
def price (x : ℝ) : ℝ := if x ≤ 0 then 18/25 else 1

theorem all_rows (w : Window x) : mass w ≤ 3/4 ∧ posMass w ≤ 1/2 := by
  constructor
  · unfold mass
    linarith [w.full,w.length]
  · unfold posMass
    rcases le_total 0 w.a with h | h
    · have r : posLen w.e (-2*w.a) ≤ 0 := by
        unfold posLen
        rw [max_eq_left (show -2*w.a ≤ 0 by linarith)]
        linarith [le_max_left 0 w.e]
      linarith [posLen_le w.ord,w.full]
    · have d : posLen w.a w.u ≤ w.a+1 := by
        unfold posLen
        rw [max_eq_left h, sub_zero]
        exact max_le (by linarith [w.lower]) w.full
      have r : posLen w.e (-2*w.a) ≤ -2*w.a := by
        unfold posLen
        rw [max_eq_right (show 0 ≤ -2*w.a by linarith)]
        linarith [le_max_left 0 w.e]
      linarith

theorem damped_rows (w : Window x) (hx : x ≤ 0) :
    mass w ≤ 41/75 ∧ posMass w ≤ 203/600 := by
  unfold mass posMass
  rcases w.refl.eq_or_lt with he | he
  · rw [he]
    have d : posLen w.a w.u ≤ 2/3+1/100 := by
      unfold posLen
      have b := max_le (show (0:ℝ) ≤ 2/3+1/100 by norm_num) (w.directCap hx)
      linarith [le_max_left 0 w.a]
    have r : posLen (-2*w.a) (-2*w.a) = 0 := sub_self _
    constructor <;> linarith [w.full]
  · obtain ⟨b,c⟩ := w.reflectedCap hx he
    have d : posLen w.a w.u ≤ w.a+1 := by
      unfold posLen
      rw [max_eq_left (show w.a ≤ 0 by linarith), sub_zero]
      exact max_le (by linarith [w.lower]) w.full
    constructor <;> linarith [w.full,posLen_le w.refl]

theorem price_row (w : Window x) :
    18/25 * mass w + 7/25 * posMass w ≤ 17/25 * price x := by
  unfold price
  split
  next hx => obtain ⟨a,b⟩ := damped_rows w hx; linarith
  next => obtain ⟨a,b⟩ := all_rows w; linarith

/-- Domination of a depth-dependent positive recurrence. Children may carry arbitrary memory. -/
theorem upper {Ω : Type} (X : Ω → ℝ) (w : ℕ → (s : Ω) → Window (X s))
    (v : ℕ → Ω → ℝ) (initial : ∀ s, v 0 s ≤ price (X s))
    (step : ∀ n b, 0 ≤ b → (∀ t, v n t ≤ b * price (X t)) →
      ∀ s, v (n+1) s ≤ b * (18/25 * mass (w n s) + 7/25 * posMass (w n s))) :
    ∀ n s, v n s ≤ (17/25 : ℝ)^n * price (X s) := by
  intro n
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    intro s
    have h : 0 ≤ (17/25 : ℝ)^n := pow_nonneg (by norm_num) _
    rw [pow_succ, mul_assoc]
    exact (step n _ h ih s).trans (mul_le_mul_of_nonneg_left (price_row (w n s)) h)

theorem target_excluded : 2 * (17/25 : ℝ)^2 < 1 := by norm_num

/-- If the paid increments hold everywhere on both incident cells of
each node, the chord costs of the old rows remain sufficient. -/
theorem interpolate (t a b f g r p u v : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : f ≤ a + u) (hb : g ≤ b + v)
    (horig : (1-t)*a + t*b ≤ r)
    (hu : u ≤ p) (hv : v ≤ p) :
    (1-t)*f + t*g ≤ r+p := by
  have left := mul_le_mul_of_nonneg_left (ha.trans (add_le_add_right hu a))
    (sub_nonneg.mpr ht')
  have right := mul_le_mul_of_nonneg_left (hb.trans (add_le_add_right hv b)) ht
  linarith

theorem stage2 (l I : ℝ) : (I/l)/2 + (I/l)/4 = 3*I/(4*l) := by
  rw [div_mul_eq_div_div_swap]
  ring

/-- Splitting off the four separately justified integrals. -/
theorem ordinary (l f W P G f0 fh TP TQ : ℝ)
    (base : l*W ≤ f0 + G)
    (residual : l*(f-W+P) ≤ fh-f0)
    (direct : G ≤ TP) (other : 0 ≤ TQ) :
    l*(f+P) ≤ fh + TP + TQ := by linarith

theorem second (l f Q Tf TP TQ : ℝ)
    (base : l*f ≤ Tf) (direct : l*Q ≤ TP) (other : 0 ≤ TQ) :
    l*(f+Q) ≤ Tf + TP + TQ := by linarith

theorem gain : (58051852769:ℚ)/100000000000 < 580518528/1000000000 := by norm_num

def discount (cap : Bool) : ℝ := if cap then 164/225 else 1
def factor (cap : Bool) : ℝ := if cap then 307/450 else 3/4
def weight (cap : Bool) (x : ℝ) : ℝ := if x ≤ 0 then discount cap else 1

theorem switch_row (before now : Bool) (m p x : ℝ)
    (ma : m ≤ 3/4) (pa : p ≤ 1/2)
    (localCap : now = true → x ≤ 0 → m ≤ 41/75 ∧ p ≤ 203/600) :
    discount before*m + (1-discount before)*p ≤ factor before * weight now x := by
  by_cases hx : x ≤ 0
  · cases now
    · cases before <;> simp [discount, factor, weight, hx] <;> linarith
    · obtain ⟨a,b⟩ := localCap rfl hx
      cases before <;> simp [discount, factor, weight, hx] <;> linarith
  · cases before <;> simp [discount, factor, weight, hx] <;> linarith

def chain (caps : ℕ → Bool) : ℕ → ℝ
  | 0 => 1
  | n+1 => chain caps n * factor (caps n)

/-- A depth schedule with arbitrary auxiliary state and two possible weights. -/
theorem switching {Ω : Type} (caps : ℕ → Bool)
    (X : Ω → ℝ) (v : ℕ → Ω → ℝ)
    (m p : ℕ → Ω → ℝ)
    (initial : ∀ s, v 0 s ≤ 1/3)
    (rows : ∀ n s, m n s ≤ 3/4 ∧ p n s ≤ 1/2 ∧
      (caps (n+1) = true → X s ≤ 0 → m n s ≤ 41/75 ∧ p n s ≤ 203/600))
    (step : ∀ n b, 0 ≤ b → (∀ t, v n t ≤ b * weight (caps n) (X t)) →
      ∀ s, v (n+1) s ≤ b * (discount (caps n)*m n s + (1-discount (caps n))*p n s)) :
    ∀ n, 0 ≤ chain caps n ∧ ∀ s, v n s ≤ chain caps n * weight (caps n) (X s) := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [chain], ?_⟩
    intro s
    have a := initial s
    rw [chain, one_mul]
    unfold weight
    split
    · cases caps 0 <;> simp [discount] <;> linarith
    · linarith
  | succ n ih =>
    have hf : 0 ≤ factor (caps n) := by cases caps n <;> norm_num [factor]
    refine ⟨mul_nonneg ih.1 hf, ?_⟩
    intro s
    obtain ⟨a,b,c⟩ := rows n s
    rw [chain, mul_assoc]
    exact (step n _ ih.1 ih.2 s).trans
      (mul_le_mul_of_nonneg_left (switch_row (caps n) (caps (n+1)) _ _ _ a b c) ih.1)

theorem three_of_eight : (3/4:ℝ)^3 * (307/450)^5 < 1/16 := by norm_num

end
end Joint
#print axioms Joint.upper
#print axioms Joint.target_excluded
#print axioms Joint.interpolate
#print axioms Joint.stage2
#print axioms Joint.ordinary
#print axioms Joint.second
#print axioms Joint.gain
#print axioms Joint.switching
#print axioms Joint.three_of_eight
