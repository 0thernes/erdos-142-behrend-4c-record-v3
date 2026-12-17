import Std

/- Signed-memory part of the 17 December audit by Alexander Stephen Donahue. -/
namespace Proxy

def rho : Rat :=
  116361267613999753392476425433639567413777217 /
  4111587363591604280352806522756215603200000000000
def cubic : Rat :=
  1609135763361572331541721391100000 / 4078858350579578221990740536043207
def eps : Rat := 28 / 1000000
def lam : Rat := 580518449 / 1000000000
def kap : Rat := 7 / 1000
def absLo : Rat := 250127 / 621000

def need (p : Nat) : Rat :=
  (rho + kap * eps * absLo + cubic * kap ^ p * absLo ^ 2) / (2 * lam)

theorem stronger_test :
    0 < lam ∧ 0 < kap ∧ kap < 1 ∧ 0 < rho ∧ 0 < cubic ∧
    0 < need 3 ∧ need 3 < need 2 ∧ need 2 + 8554 / 10000000000 < eps := by
  decide +kernel

/-- The two terms linear in the absolute child displacement, excluding Q and χ. -/
def childLoss (y h : Rat) : Rat :=
  eps * kap * y.abs * h.abs + cubic * kap ^ 2 * y ^ 2 * h.abs

def coefficient (y : Rat) : Rat :=
  eps * kap * y.abs + cubic * kap ^ 2 * y ^ 2

theorem child_factor {s : Rat} (hs : 0 < s) (y : Rat) :
    childLoss y (-(kap * s)) = coefficient y * (kap * s) := by
  have h : 0 < kap * s := Rat.mul_pos (by decide +kernel) hs
  unfold childLoss coefficient
  rw [Rat.abs_neg, Rat.abs_of_nonneg (Rat.le_of_lt h), Rat.add_mul]

theorem child_normalized {s : Rat} (hs : 0 < s) (y : Rat) :
    childLoss y (-(kap * s)) / (kap * s) = coefficient y := by
  have h : 0 < kap * s := Rat.mul_pos (by decide +kernel) hs
  have hn : kap * s ≠ 0 := Ne.symm (Rat.lt_iff_le_and_ne.mp h).2
  rw [child_factor hs, Rat.mul_div_cancel hn]

private theorem sq_rat (y : Rat) : y ^ 2 = y * y := by
  rw [Rat.pow_succ y 1, Rat.pow_one]

/-- Uniform estimate for a negative child coordinate and any admissible proxy
    residual. The hypothesis on d is supplied by the separate profile check. -/
theorem isolated_loss {s y d : Rat} (hs : 0 < s) (hy : y ≤ 0)
    (hu : y.abs ≤ absLo) (hd : d.abs ≤ rho) :
    d.abs * (kap * s) + childLoss y (-(kap * s)) <
      (2 * lam * (eps - 8554 / 10000000000)) * (kap * s) := by
  have sq : y ^ 2 ≤ absLo ^ 2 := by
    have h : y * y = y.abs * y.abs := by
      rw [Rat.abs_of_nonpos hy, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [sq_rat, sq_rat, h]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hu Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_left hu (by decide +kernel))
  have h1 : eps * kap * y.abs ≤ eps * kap * absLo :=
    Rat.mul_le_mul_of_nonneg_left hu (by decide +kernel)
  have h2 : cubic * kap ^ 2 * y ^ 2 ≤ cubic * kap ^ 2 * absLo ^ 2 :=
    Rat.mul_le_mul_of_nonneg_left sq (by decide +kernel)
  have bound : d.abs + coefficient y ≤
      rho + (eps * kap * absLo + cubic * kap ^ 2 * absLo ^ 2) :=
    Rat.le_trans (Rat.add_le_add_right.mpr hd)
      (Rat.add_le_add_left.mpr (Rat.le_trans (Rat.add_le_add_right.mpr h1)
        (Rat.add_le_add_left.mpr h2)))
  have strict : rho + (eps * kap * absLo + cubic * kap ^ 2 * absLo ^ 2) <
      2 * lam * (eps - 8554 / 10000000000) := by decide +kernel
  rw [child_factor hs, ← Rat.add_mul]
  apply Rat.mul_lt_mul_of_pos_right _ (Rat.mul_pos (by decide +kernel) hs)
  apply Rat.not_le.mp
  exact fun h => Rat.not_le.mpr strict (Rat.le_trans h bound)

theorem separating_test :
    need 3 < 26 / 1000000 ∧ 26 / 1000000 < need 2 := by
  decide +kernel

#print axioms stronger_test
#print axioms child_normalized
#print axioms isolated_loss
#print axioms separating_test

end Proxy
