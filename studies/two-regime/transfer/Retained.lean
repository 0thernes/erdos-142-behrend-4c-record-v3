import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The bin correction and its propagation for a nonnegative transfer.
The hypotheses separate the real comparison, the finite row test, and
the geometry of the accepted sets. No arithmetic-progression claim is
assumed as a conclusion of these lemmas.
-/

namespace Retained
noncomputable section

variable {Ω J : Type} {lam η : ℝ}

/-- A positive transfer can gain a uniform amount even if the original
slack vanishes somewhere. Only additivity on these three profiles is needed. -/
theorem lift
    (T : (Ω → ℝ) → Ω → ℝ) (f p : Ω → ℝ) (bin : Ω → J)
    (y lower bonus upper : J → ℝ)
    (eta : 0 ≤ η)
    (spl : ∀ s, T (fun t => f t + p t + y (bin t)) s =
      T f s + T p s + T (fun t => y (bin t)) s)
    (gain : ∀ s, lam * (f s + p s) ≤ T f s)
    (envelope : ∀ s, f s + p s ≤ upper (bin s))
    (recover : ∀ s, bonus (bin s) ≤ T p s)
    (rectangle : ∀ s, lower (bin s) ≤ T (fun t => y (bin t)) s)
    (check : ∀ i, (lam + η) * y i + η * upper i ≤ bonus i + lower i) :
    ∀ s, (lam + η) * (f s + p s + y (bin s)) ≤
      T (fun t => f t + p t + y (bin t)) s := by
  intro s
  rw [spl]
  linarith only [gain s, recover s, rectangle s, check (bin s),
    mul_le_mul_of_nonneg_left (envelope s) eta]

/-- Iteration with a possibly discontinuous test on a fixed state space.
The hypotheses about the transfer can be restricted to the stated functions. -/
theorem iterate_lower
    (T : (Ω → ℝ) → Ω → ℝ) (W : Ω → ℝ) (V : ℕ → Ω → ℝ)
    (base : ∀ s, W s / 6 ≤ V 0 s)
    (positive : 0 ≤ lam)
    (step : ∀ s, lam * W s ≤ T W s)
    (domination : ∀ (n : ℕ) (c : ℝ), 0 ≤ c → (∀ t, c * W t ≤ V n t) →
      ∀ s, c * T W s ≤ V (n+1) s) :
    ∀ (n : ℕ) (s : Ω), lam ^ n / 6 * W s ≤ V n s := by
  intro n
  induction n with
  | zero =>
    intro s
    rw [pow_zero]
    linarith only [base s]
  | succ n ih =>
    intro s
    have hn : 0 ≤ lam ^ n / 6 := div_nonneg (pow_nonneg positive _) (by norm_num)
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (step s) hn,
      domination n _ hn ih s]

/-- Coordinate arithmetic for the missing negative-strip endpoint integral. -/
theorem strip_midpoint (a B g q t : ℝ) :
    ((a - g*q - t) + (a - g*q - (B-g)*q))/2 =
      a - (t + (B+g)*q)/2 := by ring

/-- The A and U restrictions allow simultaneous interval integration.
Here z is the effective state, w is gx+h, with z ≤ 1/2. -/
theorem low_inclusion (z w al ah zl : ℝ)
    (bound : al ≤ max w (z-1/2) - 1/3)
    (bound' : max w (z-1/2) - 1/3 ≤ ah)
    (hz : zl ≤ z) :
    max w (z-1/2) - 1/3 ≤ ah ∧
    min (al+1) (zl+2/3) ≤ max w (z-1/2) - 1/3 + 1 + min 0 (z-w) := by
  refine ⟨bound', ?_⟩
  by_cases hw : 0 ≤ z-w
  · rw [min_eq_left hw]
    linarith only [bound, min_le_left (al+1) (zl+2/3)]
  · rw [min_eq_right (le_of_not_ge hw)]
    linarith only [hz, le_max_left w (z-1/2), min_le_right (al+1) (zl+2/3)]

/-- The positive part of the reflected interval is always available. -/
theorem high_inclusion (z w ah zl : ℝ)
    (bound : max w (z-1/2) - 1/3 ≤ ah)
    (hz : zl ≤ z)
    (nonempty : 2/3 - 2*zl < -2*ah) :
    -2*(max w (z-1/2) - 1/3) - 2*min (1/2) (max 0 (z-w)) ≤ 2/3 - 2*zl ∧
    -2*ah ≤ -2*(max w (z-1/2) - 1/3) := by
  have q : 0 ≤ z-w := by linarith only [hz, bound, le_max_left w (z-1/2), nonempty]
  rw [max_eq_right q]
  refine ⟨?_, by linarith only [bound]⟩
  rcases le_total (1/2 : ℝ) (z-w) with h | h
  · rw [min_eq_left h]
    linarith only [hz, le_max_right w (z-1/2)]
  · rw [min_eq_right h]
    linarith only [hz, le_max_left w (z-1/2)]

theorem two_prices (lam : ℝ) (hl : lam ≤ 581 / 1000) :
    2*lam*(385/1000) <
      449/1000 - (743/100000)*(11/200)
        - (743/100000)^2*(15/400) - (743/100000)^3*(1/800) ∧
    4*lam*(63/1000) < 146711/1000000 + 2*(8579/1000000)/3 := by
  constructor <;> linarith

end
end Retained

#print axioms Retained.lift
#print axioms Retained.iterate_lower
#print axioms Retained.strip_midpoint
#print axioms Retained.low_inclusion
#print axioms Retained.high_inclusion
#print axioms Retained.two_prices
