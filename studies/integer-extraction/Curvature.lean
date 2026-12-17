import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Exact algebra used in the signed tower transfer.  The symbols F,u etc.
denote real quantities after applying the fundamental theorem of calculus.
Differentiation, finite witness checking, and the sampling argument are separate.
-/
namespace SignedTransfer

theorem plateau_cancel (L H A U E : ℝ) (hu : U = 2/3 + (2/3-E)/2) :
    (L+(U-(A+1)))/2 + (H-(-2*A-E))/4 = L/2 + H/4 := by
  linarith

theorem move_lower (A₀ A₁ U E : ℝ) :
    ((U-A₁)/2+E/4)-((U-A₀)/2+E/4) = -(A₁-A₀)/2 := by ring

theorem signed_integral (J S ε Q k x v lam : ℝ)
    (hj : J ≤ 2*lam*(v*S+Q*v^2) + 2*lam*ε*k * |x| * |v|) :
    -J/2 ≥ lam*(-(v*S+Q*v^2+ε*k * |x| * |v|)) := by
  linarith

theorem chord (w J margin : ℝ)
    (h : (J = 0 ∧ 0.15 ≤ w) ∨ (J = 0.00003 ∧ 0.4 ≤ w) ∨
         (J = 0.000001 ∧ 0.75 ≤ w))
    (he : 8/10^10*w - (5/(8*73728^2) + J/(4*73728)) ≤ margin) :
    0 ≤ margin := by
  rcases h with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;> norm_num at he <;> linarith

theorem ordinary_curvature (endpoint mixed bulk : ℝ)
    (he : endpoint ≤ 1.5*(1.2^2 + 2.4^2/4))
    (hm : mixed ≤ 0.8*(1.2*0.007+2.4*0.014/4))
    (hb : bulk ≤ 0.8*0.007^2+0.335*0.014^2) :
    endpoint + mixed + bulk < 5 := by
  linarith

theorem point_curvature (K bulk lower mixed : ℝ)
    (hK : 0 ≤ K) (hu : K ≤ 1.65)
    (hb : bulk ≤ 2.14*0.007^2*K^2+0.004116*4.15*K)
    (hl : lower ≤ 0.21*0.17*4.15*K)
    (hm : mixed ≤ 0.4*0.007*0.45*K) :
    bulk + lower + mixed ≤ 0.17*K := by
  nlinarith [mul_le_mul_of_nonneg_right hu hK]

theorem weighted_bound (ip im tp tm z : ℝ)
    (hp : ip ≤ 0.9*0.17*1.05)
    (hm : im ≤ 0.9*0.17*1.65)
    (htp : tp ≤ 2*1.19*0.061)
    (htm : tm ≤ 2*0.03*0.103)
    (hz : 0.39*1.18^2 ≤ z) :
    (2*(ip+tp-z)+(im+tm))/3 < -0.06 := by
  linarith

theorem marked_residual (I p : ℝ) (hi : I ≤ -0.06)
    (hp : p ≤ 2*(580518449/10^9)*2.36/64) :
    (3/(4*(580518449/10^9)))*I+p < 0 := by
  norm_num at hp ⊢
  linarith

theorem carry_surplus (x t σ B g δ : ℝ) :
    (B-g)*(x+σ*t)-(-g*σ*t+((B*(1-3*t)-6*δ)-g)*x-2*σ*δ)
      = (B*t+2*δ)*(σ+3*x) := by ring

theorem height_gap (x y z : ℝ) (h : x+z=2*y+1) (hy : -1/4 < y) :
    0 < x^2+z^2-2*y^2 := by
  nlinarith [sq_nonneg (x-z), congrArg (fun t : ℝ => t^2) h]

#print axioms plateau_cancel
#print axioms move_lower
#print axioms signed_integral
#print axioms chord
#print axioms ordinary_curvature
#print axioms point_curvature
#print axioms weighted_bound
#print axioms marked_residual
#print axioms carry_surplus
#print axioms height_gap
end SignedTransfer
