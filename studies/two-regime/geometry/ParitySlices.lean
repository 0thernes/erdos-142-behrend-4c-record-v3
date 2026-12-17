import Std

/- Arithmetic core of the pair-slice bound.
   The geometric hypotheses and integrations are in ../capacity/Reflection.tex.
   Quantities p,q,u are natural numerators with a common denominator.
   The real-number proof uses the same inequalities. -/
namespace ParitySlices

/-- The parity lift makes the total midpoint carry even. A positive
    coordinate carry implies a high midpoint coordinate, so in the
    zero-or-one family the sum is at most one. -/
theorem carry (m n : Int) (even : m = 2 * n) (budget : m ≤ 1) : m ≤ 0 := by
  omega

/-- In dimension k+2 the pair bounds imply the combined bound. -/
theorem combine (k p q u : Nat)
    (one : 4*q ≤ 3*((k+2)*u))
    (both : 4*((k+2)*p) + 8*q ≤ 9*((k+2)*u)) :
    4*(p+q) ≤ 3*((k+3)*u) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+2 by omega)
  have hk := Nat.mul_le_mul_left k one
  calc
    _ = (4*((k+2)*p) + 8*q) + k*(4*q) := by
       rw [Nat.mul_comm (k+2), Nat.mul_assoc, Nat.add_mul p q, Nat.mul_add q k 2]
       have h8 : 8*q = 4*(q*2) := by omega
       rw [h8, Nat.mul_add 4, Nat.mul_add 4 (q*k)]
       ac_rfl
    _ ≤ 9*((k+2)*u) + k*(3*((k+2)*u)) := Nat.add_le_add both hk
    _ = _ := by
       rw [Nat.add_mul k 3 u, Nat.mul_add 3, Nat.mul_add (k+2)]
       have h9 : 9*((k+2)*u) = (k+2)*(3*(3*u)) := by
          rw [show 9 = 3 * 3 from rfl]
          ac_rfl
       rw [h9]
       ac_rfl

private theorem step {d k a b : Nat}
    (_ha : 0 < a) (hb : 0 < b)
    (h : 3*(d+k)*a^d < 8*b^d)
    (ratio : (d+1+k)*a ≤ (d+k)*b) :
    3*(d+1+k)*a^(d+1) < 8*b^(d+1) := by
  have h1 := Nat.mul_le_mul_left (3*a^d) ratio
  have h2 := Nat.mul_lt_mul_of_pos_right h hb
  rw [Nat.pow_succ, Nat.pow_succ]
  calc
    _ = 3*a^d*((d+1+k)*a) := by ac_rfl
    _ ≤ 3*a^d*((d+k)*b) := h1
    _ = 3*(d+k)*a^d*b := by ac_rfl
    _ < 8*b^d*b := h2
    _ = _ := by ac_rfl

theorem exactlyOne (d : Nat) : 3*d*20^d < 8*23^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d < 7
    · have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · exact step (d:=d) (k:=0) (a:=20) (b:=23) (by decide) (by decide) ih (by omega)

theorem zeroOrOne (d : Nat) : 3*(d+1)*50^d < 8*59^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d < 5
    · have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide
    · exact step (d:=d) (k:=1) (a:=50) (b:=59) (by decide) (by decide) ih (by omega)

theorem large (n : Nat) : 3*(9+n+1)*50^(9+n) < 8*58^(9+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact step (d:=9+n) (k:=1) (a:=50) (b:=58) (by decide) (by decide) ih (by omega)

theorem small (d : Nat) (hd : 2 ≤ d) (he : d ≤ 3) :
    3*(d+1)*50^d < 8*58^d := by
  have cases : d = 2 ∨ d = 3 := by omega
  rcases cases with rfl|rfl <;> decide

#print axioms carry
#print axioms combine
#print axioms exactlyOne
#print axioms zeroOrOne
#print axioms large
#print axioms small
end ParitySlices
