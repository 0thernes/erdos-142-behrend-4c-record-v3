import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Volume upper bounds for coupled direct and reflected windows.
The kernel is stated in paired coordinates. Its two normalized averages
can be any operators that respect upper bounds by constants. -/
namespace PairBound
noncomputable section

structure Row where
  d : ℝ
  r : ℝ
  z : ℝ
  hn : 0 ≤ r
  hd : d ≤ 1
  hr : r ≤ 1
  hp : r ≤ 2*d
  zero : r = 0 → d ≤ 7/6 + z
  pos : 0 < r → r ≤ 1/6 + 2*z

def price (q : ℝ) (w : Row) := w.d/2 + q*w.r/4
def rate (q : ℝ) := 1/2 + q/4

theorem envelopes (q : ℝ) (l : 2/3 ≤ q) (h : q ≤ 1) (w : Row) :
    price q w ≤ rate q ∧ price q w ≤ 7/12 + w.z/2 ∧
    price q w ≤ rate q - 5/48 + w.z/4 := by
  have hq : 0 ≤ q := by linarith
  have one := mul_le_mul_of_nonneg_left w.hr hq
  have two := mul_le_mul_of_nonneg_right h w.hn
  have three := mul_nonneg (show 0 ≤ q-1/2 by linarith) (sub_nonneg.mpr w.hr)
  unfold price rate
  refine ⟨by linarith [w.hd], ?_⟩
  rcases w.hn.eq_or_lt with e | e
  · have z := w.zero e.symm
    rw [← e, mul_zero]
    constructor <;> linarith [w.hd]
  · have z := w.pos e
    constructor <;> linarith [w.hd]

theorem cancellation (b δ y : ℝ) :
    2*(b*(-y/2) - 2*δ) + (b*y+4*δ) = 0 := by ring

structure Kernel (Ω I : Type) (ε : ℝ) where
  row : Ω → Row
  solo : Ω → I → Ω
  dir : Ω → I → Ω
  refl : Ω → I → Ω
  coupled : ∀ s, 0 < (row s).r → ∀ t,
    2*(row (dir s t)).z + (row (refl s t)).z ≤ ε
  avg : Ω → Bool → (I → ℝ) → ℝ
  bounded : ∀ s j f a, (∀ t, f t ≤ a) → avg s j f ≤ a

variable {Ω I : Type} {ε q : ℝ}

def step (K : Kernel Ω I ε) (f : Ω → ℝ) (s : Ω) :=
  ((K.row s).d/2 - (K.row s).r/4) * K.avg s false (fun t => f (K.solo s t)) +
  (K.row s).r/4 * K.avg s true (fun t => f (K.dir s t) + f (K.refl s t))

def vol (K : Kernel Ω I ε) (f : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => f
  | n+1 => step K (vol K f n)

theorem compare (K : Kernel Ω I ε) (s : Ω) (f : Ω → ℝ) (a b : ℝ)
    (solo : ∀ t, f (K.solo s t) ≤ a)
    (pair : 0 < (K.row s).r → ∀ t, f (K.dir s t)+f (K.refl s t) ≤ b) :
    step K f s ≤ ((K.row s).d/2 - (K.row s).r/4)*a + (K.row s).r/4*b := by
  unfold step
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (K.bounded _ _ _ _ solo)
      (by linarith [(K.row s).hp])
  · rcases (K.row s).hn.eq_or_lt with e | e
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (K.bounded _ _ _ _ (pair e)) (by linarith)

def Budget (q ε : ℝ) : Prop :=
  ∀ a b : Row, 2*a.z+b.z ≤ ε → price q a + price q b ≤ rate q * (1+q)

theorem estimate (K : Kernel Ω I ε) (f : Ω → ℝ) (init : ∀ s, f s ≤ 1)
    (l : 2/3 ≤ q) (h : q ≤ 1) (slack : Budget q ε) :
    ∀ n s, q * vol K f (n+1) s ≤ rate q ^ n * price q (K.row s) := by
  have hq : 0 ≤ q := by linarith
  have ha : 0 ≤ rate q := by unfold rate; linarith
  intro n
  induction n with
  | zero =>
    intro s
    have z := compare K s f 1 2 (fun _ => init _) (fun _ t => by
      linarith [init (K.dir s t), init (K.refl s t)])
    rw [vol, vol, pow_zero, one_mul]
    unfold price
    have d : 0 ≤ (K.row s).d := by linarith [(K.row s).hn,(K.row s).hp]
    linarith only [mul_le_mul_of_nonneg_left z hq, mul_le_mul_of_nonneg_right h d]
  | succ n ih =>
    intro s
    have hp := pow_nonneg ha n
    let b := rate q ^ n * rate q
    have hn : 0 < q := by linarith
    have z := compare K s (vol K f (n+1)) (b/q) ((b*(1+q))/q)
      (fun t => by
        apply (le_div_iff₀ hn).mpr
        rw [mul_comm]
        exact (ih _).trans (mul_le_mul_of_nonneg_left
          (envelopes q l h (K.row (K.solo s t))).1 hp))
      (fun hr t => by
        apply (le_div_iff₀ hn).mpr
        have pairPrice : price q (K.row (K.dir s t)) + price q (K.row (K.refl s t)) ≤
            rate q * (1+q) := by
          exact slack _ _ (K.coupled s hr t)
        dsimp [b]
        linarith only [ih (K.dir s t), ih (K.refl s t),
          mul_le_mul_of_nonneg_left pairPrice hp])
    rw [vol, pow_succ]
    refine (mul_le_mul_of_nonneg_left z hq).trans ?_
    change q * (_ + _) ≤ b * price q (K.row s)
    unfold price
    have v1 : q * (b/q) = b := mul_div_cancel₀ _ hn.ne'
    have v2 : q * (b*(1+q)/q) = b*(1+q) := mul_div_cancel₀ _ hn.ne'
    linarith only [congrArg (fun t => ((K.row s).d/2 - (K.row s).r/4)*t) v1,
      congrArg (fun t => (K.row s).r/4*t) v2]

theorem general (K : Kernel Ω I ε) (f : Ω → ℝ) (init : ∀ s, f s ≤ 1)
    (l : 2/3 ≤ q) (h : q ≤ 1) (slack : Budget q ε) (n : ℕ) (s : Ω) :
    q * vol K f n s ≤ rate q ^ n := by
  cases n with
  | zero =>
    rw [vol,pow_zero]
    exact (mul_le_mul_of_nonneg_left (init s) (by linarith : 0 ≤ q)).trans (by simpa using h)
  | succ n =>
    rw [pow_succ]
    exact (estimate K f init l h slack n s).trans
      (mul_le_mul_of_nonneg_left (envelopes q l h (K.row s)).1
        (pow_nonneg (by unfold rate; linarith) _))

theorem growth (K : Kernel Ω I ε) (f : Ω → ℝ) (init : ∀ s, f s ≤ 1)
    (l : 2/3 ≤ q) (h : q ≤ 1) (slack : 23/48 + ε/4 ≤ q*rate q) (n : ℕ) (s : Ω) :
    q * vol K f n s ≤ rate q ^ n := by
  apply general K f init l h _ n s
  intro a b hab
  linarith only [slack, hab, (envelopes q l h a).2.1, (envelopes q l h b).2.2]

theorem exact_pair (K : Kernel Ω I 0) (f : Ω → ℝ) (init : ∀ s, f s ≤ 1)
    (n : ℕ) (s : Ω) :
    (177/250) * vol K f n s ≤ (677/1000 : ℝ) ^ n := by
  have a : (677/1000:ℝ) = rate (177/250) := by unfold rate; norm_num
  rw [a]
  exact growth K f init (by norm_num) (by norm_num) (by unfold rate; norm_num) n s

theorem tolerant_pair (K : Kernel Ω I (2/5)) (f : Ω → ℝ) (init : ∀ s, f s ≤ 1)
    (n : ℕ) (s : Ω) :
    (103/125) * vol K f n s ≤ (353/500 : ℝ) ^ n := by
  have a : (353/500:ℝ) = rate (103/125) := by unfold rate; norm_num
  rw [a]
  exact growth K f init (by norm_num) (by norm_num) (by unfold rate; norm_num) n s

theorem target : 2 * (353/500:ℝ)^2 < 1 := by norm_num

def qStar : ℝ := (Real.sqrt 105 - 6)/6

theorem root_data : 2/3 ≤ qStar ∧ qStar ≤ 1 ∧
    qStar * rate qStar = 23/48 ∧ rate qStar = (6+Real.sqrt 105)/24 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105)
  have hn := Real.sqrt_nonneg 105
  unfold rate qStar
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · linarith
  · ring

theorem sharp_upper (K : Kernel Ω I 0) (f : Ω → ℝ) (init : ∀ s, f s ≤ 1)
    (n : ℕ) (s : Ω) : qStar * vol K f n s ≤ ((6+Real.sqrt 105)/24)^n := by
  obtain ⟨l,h,e,g⟩ := root_data
  rw [← g]
  exact growth K f init l h (by linarith) n s

def hi : Row := ⟨1,1,5/12,by norm_num,by norm_num,by norm_num,by norm_num,
  by norm_num,by norm_num⟩
def lo : Row := ⟨23/24,0,-5/24,by norm_num,by norm_num,by norm_num,by norm_num,
  by norm_num,by norm_num⟩

/-- The relaxed optimum needs only two states. The average is evaluation. -/
def exampleKernel : Kernel Bool Unit 0 where
  row := fun s => if s then hi else lo
  solo := fun _ _ => true
  dir := fun _ _ => false
  refl := fun _ _ => true
  coupled := by intro s _ t; norm_num [hi,lo]
  avg := fun _ _ f => f ()
  bounded := fun _ _ _ _ h => h ()

def eigen (s : Bool) : ℝ := if s then 1 else qStar

theorem attained (n : ℕ) (s : Bool) :
    vol exampleKernel eigen n s = rate qStar ^ n * eigen s := by
  induction n generalizing s with
  | zero => simp [vol]
  | succ n ih =>
    rw [vol]
    unfold step
    simp only [ih]
    have he := root_data.2.2.1
    cases s
    · simp [exampleKernel,lo,hi,eigen,pow_succ]
      linarith only [congrArg (fun t => rate qStar ^ n * t) he]
    · simp [exampleKernel,lo,hi,eigen,pow_succ,rate]
      ring

theorem attained_at_root (n : ℕ) :
    (∀ s, eigen s ≤ 1) ∧
    vol exampleKernel eigen n true = ((6+Real.sqrt 105)/24)^n := by
  constructor
  · intro s
    cases s <;> simp [eigen,root_data.2.1]
  · rw [attained,root_data.2.2.2]
    simp [eigen]

/-- The exact tolerance at which the relaxed class reaches the target. -/
def cutoff : ℝ := Real.sqrt 2 - 3/4
def qc : ℝ := 2*Real.sqrt 2 - 2

theorem critical_data :
    1/4 ≤ cutoff ∧ cutoff ≤ 3/4 ∧ 4/5 ≤ qc ∧ qc ≤ 1 ∧
    qc * rate qc = 1/2 + qc*(cutoff-1/4)/4 ∧ rate qc = Real.sqrt 2 / 2 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nn := Real.sqrt_nonneg 2
  unfold qc cutoff rate
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · linarith
  · ring

theorem width_budget {t : ℝ} (ht : 1/4 ≤ t) (he : ε ≤ t) (hq : 0 ≤ q)
    (pay : 1/2 + q*(t-1/4)/4 ≤ q*rate q) : Budget q ε := by
  intro a b hab
  have width : a.r + b.r ≤ 3/4+t := by
    rcases a.hn.eq_or_lt with ha | ha
    · linarith [b.hr]
    rcases b.hn.eq_or_lt with hb | hb
    · linarith [a.hr]
    linarith [a.pos ha,b.pos hb,b.hr]
  have priceSum := mul_le_mul_of_nonneg_left width hq
  unfold price rate
  unfold rate at pay
  linarith only [a.hd,b.hd,priceSum,pay]

theorem below_cutoff (he : ε < cutoff) :
    ∃ p : ℝ, 2/3 ≤ p ∧ p ≤ 1 ∧ rate p < Real.sqrt 2/2 ∧ Budget p ε := by
  obtain ⟨loC,hiC,loQ,hiQ,eq,eq'⟩ := critical_data
  have strong : 1/4 < cutoff := by unfold cutoff qc at *; linarith
  let t := max (1/4 : ℝ) ε
  have ht : 1/4 ≤ t := le_max_left _ _
  have hu : t < cutoff := max_lt strong he
  let p := qc - (cutoff-t)/8
  have pl : 2/3 ≤ p := by dsimp [p]; linarith
  have ph : p ≤ 1 := by dsimp [p]; linarith
  refine ⟨p,pl,ph,?_,width_budget ht (le_max_right _ _) (by linarith : 0 ≤ p) ?_⟩
  · rw [← eq']
    unfold rate
    dsimp [p]
    linarith
  · have nonneg := mul_nonneg (sub_nonneg.mpr hu.le)
      (show 0 ≤ 2*qc - (1/2 + (p+qc)/4 - (t-1/4)/4) by linarith)
    unfold rate at eq ⊢
    dsimp [p] at nonneg ⊢
    linarith only [nonneg,eq]

theorem strict_upper (he : ε < cutoff) (K : Kernel Ω I ε) (f : Ω → ℝ)
    (init : ∀ s, f s ≤ 1) :
    ∃ p : ℝ, 2/3 ≤ p ∧ rate p < Real.sqrt 2/2 ∧
      ∀ n s, p * vol K f n s ≤ rate p ^ n := by
  obtain ⟨p,l,h,a,b⟩ := below_cutoff he
  exact ⟨p,l,a,general K f init l h b⟩

theorem threshold_upper (K : Kernel Ω I cutoff) (f : Ω → ℝ)
    (init : ∀ s, f s ≤ 1) (n : ℕ) (s : Ω) :
    qc * vol K f n s ≤ (Real.sqrt 2/2)^n := by
  obtain ⟨a,_,l,h,p,e⟩ := critical_data
  rw [← e]
  exact general K f init (by linarith) h
    (width_budget a le_rfl (by linarith) p.symm.le) n s

def criticalRow : Row where
  d := 1
  r := cutoff - 1/4
  z := (cutoff-5/12)/2
  hn := by linarith [critical_data.1]
  hd := le_rfl
  hr := by linarith [critical_data.2.1]
  hp := by linarith [critical_data.2.1]
  zero := by intro h; linarith
  pos := by intro h; linarith

def criticalKernel : Kernel Bool Unit cutoff where
  row := fun s => if s then hi else criticalRow
  solo := fun _ _ => true
  dir := fun _ _ => false
  refl := fun _ _ => true
  coupled := by intro s _ t; simp [hi,criticalRow]; linarith
  avg := fun _ _ f => f ()
  bounded := fun _ _ _ _ h => h ()

def ceigen (s : Bool) : ℝ := if s then 1 else qc

theorem critical_attained (n : ℕ) (s : Bool) :
    vol criticalKernel ceigen n s = rate qc ^ n * ceigen s := by
  induction n generalizing s with
  | zero => simp [vol]
  | succ n ih =>
    rw [vol]
    unfold step
    simp only [ih]
    have he := critical_data.2.2.2.2.1
    cases s
    · simp [criticalKernel,criticalRow,hi,ceigen,pow_succ]
      linarith only [congrArg (fun t => rate qc ^ n * t) he]
    · simp [criticalKernel,criticalRow,hi,ceigen,pow_succ,rate]
      ring

theorem threshold_example (n : ℕ) :
    (∀ s, ceigen s ≤ 1) ∧ vol criticalKernel ceigen n true = (Real.sqrt 2/2)^n := by
  constructor
  · intro s
    cases s <;> simp [ceigen,critical_data.2.2.2.1]
  · rw [critical_attained,critical_data.2.2.2.2.2]
    simp [ceigen]
end
end PairBound
#print axioms PairBound.cancellation
#print axioms PairBound.exact_pair
#print axioms PairBound.tolerant_pair
#print axioms PairBound.target
#print axioms PairBound.sharp_upper
#print axioms PairBound.attained_at_root
#print axioms PairBound.general
#print axioms PairBound.below_cutoff
#print axioms PairBound.threshold_example
#print axioms PairBound.strict_upper
#print axioms PairBound.threshold_upper
