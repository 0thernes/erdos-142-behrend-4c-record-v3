-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026
/-!
For ordinary rows with x ≤ 0, take a positive scale D and let
H = D h, U = D β x, Q = D (T - g x) all be integers.
The row chooses P = 4 D p. A high interval has lower endpoint
P + 2 D and upper endpoint min (P + 3 D) (2 D + 2 U)
in the same units. The strict inequality on the endpoints allows
a rational midpoint even when there is no integer strictly between them.
-/
set_option autoImplicit false
namespace SignedRow

def start (D H U Q : Int) : Int := max (2*H) (min (2*U-D) (2*Q))

def high (D H U Q : Int) : Prop :=
  let P := start D H U Q
  P + 2*D < min (P + 3*D) (2*D + 2*U)

theorem threshold {D H U Q : Int} (pos : 0 < D) (mem : -D ≤ 2*H)
    (nonpos : U ≤ 0) : high D H U Q ↔ H < U := by
  have hp : start D H U Q = 2*H := by
    unfold start
    omega
  unfold high
  rw [hp]
  omega

theorem zero_memory {D U Q : Int} (pos : 0 < D) (nonpos : U ≤ 0) :
    ¬ high D 0 U Q := by
  rw [threshold pos (by omega) nonpos]
  omega

/-- At x=0 and h=−7/1000 the choice y=499/1000 is strictly inside
the high interval. The proof is independent of the scaled Q. -/
theorem negative_example (Q : Int) :
    let P := start 1000 (-7) 0 Q
    P + 2000 < 1996 ∧ 1996 < min (P + 3000) 2000 := by
  unfold start
  omega

#print axioms threshold
#print axioms zero_memory
#print axioms negative_example
end SignedRow
