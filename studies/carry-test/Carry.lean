import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A depth-three obstruction for stationary adjacent-window towers.
All widths in this file are measured before changing variables. -/
namespace CarryTest
noncomputable section

structure Window where
  a : ℝ
  b : ℝ
  p : ℝ
  hb : 0 ≤ b
  ba : b ≤ a
  ha : a ≤ 1/2
  cap : b ≤ 1/4

def terminal (t : ℝ) := 1/6 < t ∧ t < 1/2

/-- A subset of the second and third coordinate choices. On reflected
pieces we only need representatives with 1/2 - 2t in the terminal arc. -/
def accepts (w : Window) (x t : ℝ) : Prop :=
  (w.p < x ∧ x < w.p + w.a ∧ terminal t) ∨
  (w.p+w.a < x ∧ x < w.p+w.a+w.b ∧ terminal (1/2 - 2*t))

/-- Two copies of D and one copy of R sum to the half vector mod one.
Distinct terminal coordinates guarantee distinct direct endpoints. -/
def bad (D R : Window) : Prop :=
  ∃ (x y z u v w : ℝ) (k : ℤ),
    accepts D x u ∧ accepts D y v ∧ accepts R z w ∧
    x+y+z = 1/2 + (k:ℝ) ∧ u+v+w = 1/2 ∧ u ≠ v

theorem split2 {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (hu : t < p+q) :
    ∃ x y : ℝ, 0 < x ∧ x < p ∧ 0 < y ∧ y < q ∧ x+y=t := by
  have h : max 0 (t-q) < min p t :=
    max_lt (lt_min hp ht) (lt_min (by linarith) (by linarith))
  obtain ⟨x,h1,h2⟩ := exists_between h
  obtain ⟨h3,h4⟩ := max_lt_iff.mp h1
  obtain ⟨h5,h6⟩ := lt_min_iff.mp h2
  exact ⟨x,t-x,h3,h5,by linarith,by linarith,by ring⟩

theorem split3 {p q r t : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ht : 0 < t) (hu : t < p+q+r) :
    ∃ x y z : ℝ, 0 < x ∧ x < p ∧ 0 < y ∧ y < q ∧ 0 < z ∧ z < r ∧ x+y+z=t := by
  obtain ⟨s,z,h1,h2,h3,h4,eq⟩ := split2 (add_pos hp hq) hr ht hu
  obtain ⟨x,y,h5,h6,h7,h8,eq'⟩ := split2 hp hq h1 h2
  exact ⟨x,y,z,h5,h6,h7,h8,h3,h4,by linarith⟩

theorem wrap (a : ℝ) : ∃ k : ℤ, 0 < 1/2+(k:ℝ)-a ∧ 1/2+(k:ℝ)-a ≤ 1 := by
  refine ⟨⌊a-1/2⌋+1, ?_⟩
  push_cast
  constructor <;> linarith [Int.floor_le (a-1/2), Int.lt_floor_add_one (a-1/2)]

theorem mixed (D R : Window) (b : 0 < D.b)
    (wide : 1 < D.a+D.b+R.a+R.b) : bad D R := by
  have a : 0 < D.a := by linarith [D.ba]
  have c : 0 < R.a := by linarith [D.ha,D.cap,R.cap]
  obtain ⟨k,l,h⟩ := wrap (2*D.p+R.p+D.a)
  let t := 1/2+(k:ℝ)-(2*D.p+R.p+D.a)
  change 0 < t at l
  change t ≤ 1 at h
  by_cases ht : t < D.b+D.a+R.a
  · obtain ⟨x,y,z,xl,xh,yl,yh,zl,zh,eq⟩ := split3 b a c l ht
    refine ⟨D.p+D.a+x,D.p+y,R.p+z,1/12,5/24,5/24,k,
      Or.inr ⟨by linarith,by linarith,by norm_num [terminal]⟩,
      Or.inl ⟨by linarith,by linarith,by norm_num [terminal]⟩,
      Or.inl ⟨by linarith,by linarith,by norm_num [terminal]⟩,?_,by norm_num,by norm_num⟩
    dsimp [t] at eq
    linarith
  · have e : 0 < R.b := by linarith
    obtain ⟨x,y,z,xl,xh,yl,yh,zl,zh,eq⟩ :=
      split3 b a e (show 0 < t-R.a by linarith) (by linarith)
    refine ⟨D.p+D.a+x,D.p+y,R.p+R.a+z,1/12,1/3,1/12,k,
      Or.inr ⟨by linarith,by linarith,by norm_num [terminal]⟩,
      Or.inl ⟨by linarith,by linarith,by norm_num [terminal]⟩,
      Or.inr ⟨by linarith,by linarith,by norm_num [terminal]⟩,?_,by norm_num,by norm_num⟩
    dsimp [t] at eq
    linarith

theorem last_reflected (D R : Window) (wide : 1 < 2*D.a+R.b) : bad D R := by
  have a : 0 < D.a := by linarith [R.cap]
  have e : 0 < R.b := by linarith [D.ha]
  obtain ⟨k,l,h⟩ := wrap (2*D.p+R.p+R.a)
  obtain ⟨x,y,z,xl,xh,yl,yh,zl,zh,eq⟩ := split3 a a e l (by linarith)
  refine ⟨D.p+x,D.p+y,R.p+R.a+z,3/16,11/48,1/12,k,
    Or.inl ⟨by linarith,by linarith,by norm_num [terminal]⟩,
    Or.inl ⟨by linarith,by linarith,by norm_num [terminal]⟩,
    Or.inr ⟨by linarith,by linarith,by norm_num [terminal]⟩,by linarith,by norm_num,by norm_num⟩

/-- The critical two-state proposal has both direct widths one half. -/
theorem full_direct_fails (D R : Window) (d : D.a=1/2) (b : 0 < R.b) :
    bad D R := last_reflected D R (by linarith)

def q : ℝ := (Real.sqrt 10 - 2)/2
def ρ : ℝ := (2 + Real.sqrt 10)/8
def V (w : Window) : ℝ := w.a+q*w.b

theorem constants : 1/2 ≤ q ∧ q ≤ 1 ∧ ρ = 1/2+q/4 ∧ q*ρ=3/8 ∧ ρ < 13/20 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  have h := Real.sqrt_nonneg 10
  unfold q ρ
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · ring
  · linarith
  · nlinarith

theorem solo_bound (w : Window) : V w ≤ ρ := by
  obtain ⟨l,_,e,_,_⟩ := constants
  unfold V
  linarith only [w.ha,e,mul_le_mul_of_nonneg_left w.cap (by linarith : 0 ≤ q)]

theorem pair_bound (D R : Window) (safe : ¬bad D R) :
    V D+V R ≤ ρ*(1+q) := by
  obtain ⟨l,h,e,g,_⟩ := constants
  unfold V
  rcases D.hb.eq_or_lt with hb | hb
  · have w : 2*D.a+R.b ≤ 1 := le_of_not_gt (fun a => safe (last_reflected D R a))
    rw [← hb,mul_zero]
    linarith only [w,R.ha,e,g,mul_le_mul_of_nonneg_left R.cap (sub_nonneg.mpr l)]
  · have w : D.a+D.b+R.a+R.b ≤ 1 :=
      le_of_not_gt (fun a => safe (mixed D R hb a))
    linarith only [w,l,e,g,mul_le_mul_of_nonneg_right h D.hb,mul_le_mul_of_nonneg_right h R.hb]

/-- The recurrence can have arbitrary auxiliary states. The price
comparison is the integral estimate after pairing equal masses. -/
theorem volume {Ω : Type} (W : Ω → Window) (v : ℕ → Ω → ℝ)
    (initial : ∀ s, v 0 s ≤ (W s).a + (W s).b)
    (step : ∀ n c, 0 ≤ c → (∀ s, q*v n s ≤ c*V (W s)) →
      (∀ w, V w ≤ ρ) → (∀ D R, ¬ bad D R → V D + V R ≤ ρ*(1+q)) →
      ∀ s, q*v (n+1) s ≤ c*((W s).a-(W s).b)*ρ + c*(W s).b*(ρ*(1+q))) :
    ∀ n s, q*v n s ≤ ρ^n*V (W s) := by
  obtain ⟨l,h,e,_,_⟩ := constants
  intro n
  induction n with
  | zero =>
    intro s
    have p : 0 ≤ (W s).a := (W s).hb.trans (W s).ba
    rw [pow_zero,one_mul]
    unfold V
    linarith only [mul_le_mul_of_nonneg_left (initial s) (by linarith : 0 ≤ q),
      mul_le_mul_of_nonneg_right h p]
  | succ n ih =>
    intro s
    have r := step n _ (pow_nonneg (by linarith : 0 ≤ ρ) n) ih solo_bound pair_bound s
    rw [pow_succ]
    unfold V
    linarith only [r]

/-- Reconstruct the reflected midpoint by halving the direct tails.
The integer k records the permitted torus lift. -/
theorem midpoint (D R : Window) (collision : bad D R) (t : ℝ) :
    ∃ (x y u v : ℝ) (k : ℤ),
    accepts D x u ∧ accepts D y v ∧
    accepts R (1/2 - 2*((x+y)/2) + (k:ℝ)) (1/2 - 2*((u+v)/2)) ∧
    t+t-2*(t+1/2) = -1 ∧ u ≠ v := by
  obtain ⟨x,y,z,u,v,w,k,hx,hy,hz,a,c,ne⟩ := collision
  refine ⟨x,y,u,v,k,hx,hy,?_,by ring,ne⟩
  rw [show 1/2 - 2*((x+y)/2) + (k:ℝ) = z by linarith,
    show 1/2 - 2*((u+v)/2) = w by linarith]
  exact hz

structure Law (Ω I : Type) where
  W : Ω → Window
  solo : Ω → I → Ω
  direct : Ω → I → Ω
  reflected : Ω → I → Ω
  safe : ∀ s, 0 < (W s).b → ∀ i, ¬bad (W (direct s i)) (W (reflected s i))
  avg : Ω → Bool → (I → ℝ) → ℝ
  bounded : ∀ s j f c, (∀ i, f i ≤ c) → avg s j f ≤ c

variable {Ω I : Type}
def transfer (K : Law Ω I) (f : Ω → ℝ) (s : Ω) : ℝ :=
  ((K.W s).a-(K.W s).b)*K.avg s false (fun i => f (K.solo s i)) +
  (K.W s).b*K.avg s true (fun i => f (K.direct s i)+f (K.reflected s i))

def mass (K : Law Ω I) : ℕ → Ω → ℝ
  | 0 => fun s => (K.W s).a+(K.W s).b
  | n+1 => transfer K (mass K n)

theorem law_bound (K : Law Ω I) (n : ℕ) (s : Ω) :
    q*mass K n s ≤ ρ^n*V (K.W s) := by
  refine volume K.W (mass K) (fun _ => le_rfl) ?_ n s
  intro j c hc induct solo pair z
  have hq : 0 < q := by linarith [constants.1]
  have single : K.avg z false (fun i => mass K j (K.solo z i)) ≤ (c*ρ)/q := by
    apply K.bounded
    intro i
    rw [le_div_iff₀ hq,mul_comm]
    exact (induct _).trans (mul_le_mul_of_nonneg_left (solo _) hc)
  have inside : q * ((K.W z).b * K.avg z true
      (fun i => mass K j (K.direct z i) + mass K j (K.reflected z i))) ≤
      c*(K.W z).b*(ρ*(1+q)) := by
    rcases (K.W z).hb.eq_or_lt with e | e
    · simp [← e]
    · have paired : K.avg z true
          (fun i => mass K j (K.direct z i) + mass K j (K.reflected z i)) ≤
          (c*(ρ*(1+q)))/q := by
        apply K.bounded
        intro i
        rw [le_div_iff₀ hq]
        linarith only [induct (K.direct z i),induct (K.reflected z i),
          mul_le_mul_of_nonneg_left (pair _ _ (K.safe z e i)) hc]
      linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mp paired) (K.W z).hb]
  rw [mass,transfer,mul_add]
  refine add_le_add ?_ inside
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mp single)
    (sub_nonneg.mpr (K.W z).ba)]
end
end CarryTest
#print axioms CarryTest.mixed
#print axioms CarryTest.last_reflected
#print axioms CarryTest.full_direct_fails
#print axioms CarryTest.constants
#print axioms CarryTest.pair_bound
#print axioms CarryTest.volume
#print axioms CarryTest.midpoint
#print axioms CarryTest.law_bound
