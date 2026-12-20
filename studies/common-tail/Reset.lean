import Carry

/-! Common-continuation obstruction in real lifts.
Only the elementary interval splitting and integer floor lemmas are imported from Carry. -/
namespace CommonTail
noncomputable section
open CarryTest (split2 split3 wrap)

structure Row where
  p : ℝ
  a : ℝ
  b : ℝ
  lower : 0 ≤ b
  order : b ≤ a
  cap : b ≤ 1/4
  width : a ≤ 1/2
  adjacent : 0 < b → a = 1/2

def free (X : Row) (x : ℝ) := X.p+X.b < x ∧ x < X.p+X.a
def refl (X : Row) (x : ℝ) := X.p+1/2 < x ∧ x < X.p+1/2+X.b
def Third (H K : Row) : Prop :=
  ∃ (x y z : ℝ) (k : ℤ), refl H x ∧ free K y ∧ free H z ∧
    2*x+2*y-z=1/2+(k:ℝ)

/-- One reflected second branch needs a weighted relation in the third coordinate. -/
theorem third (H K : Row) (h : 0 < H.b) (k : 0 < K.b) (same : H.b = K.b) :
    Third H K := by
  have a := H.adjacent h
  have b := K.adjacent k
  obtain ⟨n,l,u⟩ := wrap (2*(H.p+1/2)+2*(K.p+K.b)-(H.p+H.a))
  obtain ⟨x,y,z,xl,xu,yl,yu,zl,zu,eq⟩ := split3
    (show 0 < 2*H.b by linarith)
    (show 0 < 2*(K.a-K.b) by linarith [K.cap])
    (show 0 < H.a-H.b by linarith [H.cap]) l (by linarith [H.cap])
  refine ⟨H.p+1/2+x/2,K.p+K.b+y/2,H.p+H.a-z,n,?_,?_,?_,?_⟩
  · exact ⟨by linarith,by linarith⟩
  · exact ⟨by linarith,by linarith⟩
  · exact ⟨by linarith,by linarith⟩
  · linarith

/-- Split at the open cut between the free and reflected pieces of H. -/
def Sweep (X Y H : Row) : Prop :=
  ∃ (x y z : ℝ) (k : ℤ), free X x ∧ refl Y y ∧
    ((free H z ∧ Third H H) ∨ refl H z) ∧ x+y+z=1/2+(k:ℝ)

def offset (X Y H : Row) := (X.p+X.b)+(Y.p+1/2)+(H.p+H.b)

theorem sweep (X Y H : Row) (hx : X.b < X.a) (hy : 0 < Y.b) (hh : 0 < H.b)
    (n : ℤ) (l : 0 < 1/2+(n:ℝ)-offset X Y H)
    (u : 1/2+(n:ℝ)-offset X Y H < X.a-X.b+Y.b+1/2) : Sweep X Y H := by
  have ha := H.adjacent hh
  have hx' := sub_pos.mpr hx
  have hu : 0 < H.a-H.b := by linarith [H.cap]
  unfold offset at l u
  let t := 1/2+(n:ℝ)-((X.p+X.b)+(Y.p+1/2)+(H.p+H.b))
  change 0 < t at l
  change t < _ at u
  by_cases lt : t < X.a-X.b+Y.b+(H.a-H.b)
  · obtain ⟨x,y,z,xl,xu,yl,yu,zl,zu,eq⟩ := split3 hx' hy hu l lt
    refine ⟨X.p+X.b+x,Y.p+1/2+y,H.p+H.b+z,n,⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,Or.inl ⟨⟨by linarith,by linarith⟩,third H H hh hh rfl⟩,?_⟩
    dsimp [t] at eq
    linarith
  · obtain ⟨x,y,z,xl,xu,yl,yu,zl,zu,eq⟩ :=
      split3 hx' hy hh (show 0 < t-(H.a-H.b) by linarith) (by linarith)
    refine ⟨X.p+X.b+x,Y.p+1/2+y,H.p+1/2+z,n,⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,Or.inr ⟨by linarith,by linarith⟩,?_⟩
    dsimp [t] at eq
    linarith

theorem wide (X Y H : Row) (hy : 0 < Y.b) (hh : 0 < H.b)
    (big : 1/2 < X.a-X.b+Y.b) : Sweep X Y H := by
  obtain ⟨n,l,u⟩ := wrap (offset X Y H)
  exact sweep X Y H (by linarith [Y.cap]) hy hh n l (by linarith)

/-- H at the input t leads to A. At the second level the same t can
be used on the remaining H slot, once the unit-length sweep is tight. -/
def Edge (A H : Row) (t : ℝ) : Prop :=
  ∃ (x y : ℝ) (k : ℤ), free A x ∧ refl H y ∧ Third H A ∧
    x+y+(H.p+t)=1/2+(k:ℝ)

def Hit (A H : Row) (t : ℝ) := Sweep A H H ∨ Sweep H A H ∨ Edge A H t

theorem forced (A H : Row) (t : ℝ) (lt : 0 < t) (ut : t < H.b)
    (unsafeWidth : 1/2 < A.a+H.b) : Hit A H t := by
  have hh : 0 < H.b := lt.trans ut
  rcases lt_trichotomy A.b H.b with low | eq | high
  · have size : 1/2 < A.a-A.b+H.b := by
      rcases A.lower.eq_or_lt with n | n
      · linarith
      · linarith [A.adjacent n]
    exact Or.inl (wide A H H hh hh size)
  · have ha : 0 < A.b := by linarith
    have a := A.adjacent ha
    obtain ⟨n,l,u⟩ := wrap (offset A H H)
    rcases u.lt_or_eq with less | tight
    · exact Or.inl (sweep A H H (by linarith [A.cap]) hh hh n l (by linarith))
    · obtain ⟨x,y,xl,xu,yl,yu,s⟩ := split2 (show 0 < A.a-A.b by linarith [A.cap]) hh
        (show 0 < H.b-t by linarith) (by linarith [H.cap])
      refine Or.inr (Or.inr ⟨A.p+A.b+x,H.p+1/2+y,n-1,⟨by linarith,by linarith⟩,
        ⟨by linarith,by linarith⟩,third H A hh ha eq.symm,?_⟩)
      unfold offset at tight
      push_cast
      linarith
  · exact Or.inr (Or.inl (wide H A H (hh.trans high) hh (by linarith [H.adjacent hh])))

theorem necessary (A H : Row) (t : ℝ) (lt : 0 < t) (ut : t < H.b)
    (safe : ¬Hit A H t) : A.b=0 ∧ A.a ≤ 1/2-H.b := by
  have l := le_of_not_gt (fun h => safe (forced A H t lt ut h))
  have hh := lt.trans ut
  constructor
  · by_contra n
    linarith [A.adjacent (lt_of_le_of_ne A.lower (Ne.symm n))]
  · linarith

/-- The first-coordinate endpoints are distinct before reduction modulo one. -/
theorem first (h t : ℝ) (lo : 0 < t) (hi : t < h) (cap : h ≤ 1/4) :
    ∃ w m : ℝ, h < w ∧ w < 1/2 ∧ 1/2 < m ∧ m < 1/2+h ∧
      t+w-2*m = -1 ∧ 0 < w-t ∧ w-t < 1 := by
  refine ⟨(3*h-t)/2,1/2+(t+3*h)/4,?_⟩
  constructor
  · linarith
  refine ⟨by linarith,by linarith,by linarith,by ring,by linarith,by linarith⟩

/-- One arbitrary accepted suffix point s is enough in each coordinate.
If the next branch is reflected again its input is (1/2-s)/2. -/
theorem suffix (s : ℝ) :
    1/2-2*((1/2-s)/2) = s ∧
    (1/2-s)/2+(1/2-s)/2+s = 1/2 ∧
    2*((1/2-s)/2)+2*s-s = 1/2 := by
  exact ⟨by ring,by ring,by ring⟩

theorem lift_third (x y z : ℝ) (k : ℤ) (h : 2*x+2*y-z = 1/2+(k:ℝ)) :
    1/2-2*(1/2-x-y) = z+(k:ℝ) := by linarith

def rate : ℝ := (1+Real.sqrt 2)/4
theorem rate_id : 1/2 < rate ∧ rate < 61/100 ∧ rate^2 = rate/2+1/16 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  unfold rate
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · linarith

theorem coeff (h : ℝ) : h*(1/2-h) ≤ 1/16 := by nlinarith [sq_nonneg (h-1/4)]

theorem powers (v : ℕ → ℝ) (v0 : v 0 ≤ 1) (v1 : v 1 ≤ 3/4)
    (recurrence : ∀ n, v (n+2) ≤ v (n+1)/2 + v n/16) :
    ∀ n, v n ≤ 2*rate^n := by
  obtain ⟨l,_,e⟩ := rate_id
  have both : ∀ n, v n ≤ 2*rate^n ∧ v (n+1) ≤ 2*rate^(n+1) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero,zero_add,pow_one]
      constructor <;> linarith
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      change v (n+2) ≤ 2*rate^(n+2)
      rw [pow_add]
      have b := congrArg (fun z => rate^n*z) e
      have j := ih.2
      rw [pow_succ] at j
      linarith only [recurrence n,ih.1,j,b]
  exact fun n => (both n).1

/-- Volume of H and the children reached through its paired prefix. The
average may be any normalized average bounded by pointwise constants.
The law for a child with b = 0 is precisely the all-direct transition. -/
theorem safe_growth (H : Row) (A : ℝ → Row)
    (safe : ∀ t, 0 < t → t < H.b → ¬Hit (A t) H t)
    (v : ℕ → ℝ) (child : ℕ → ℝ → ℝ) (avg : (ℝ → ℝ) → ℝ)
    (nonneg : ∀ n, 0 ≤ v n)
    (v0 : v 0 ≤ 1) (v1 : v 1 ≤ 3/4)
    (bound : ∀ f c, 0 < H.b → (∀ t, 0 < t → t < H.b → f t ≤ c) → avg f ≤ c)
    (inactive : ∀ n t, 0 < t → t < H.b → (A t).b = 0 →
      child (n+1) t = (A t).a * v n)
    (step : ∀ n, v (n+1) = H.a * v n + H.b * avg (child n)) :
    ∀ n, v n ≤ 2*rate^n := by
  apply powers v v0 v1
  intro n
  have h0 := mul_le_mul_of_nonneg_right H.width (nonneg (n+1))
  have h1 : H.b * avg (child (n+1)) ≤ v n / 16 := by
    rcases H.lower.eq_or_lt with hz | hz
    · rw [← hz,zero_mul]
      linarith [nonneg n]
    have hc : avg (child (n+1)) ≤ (1/2-H.b)*v n := by
      apply bound _ _ hz
      intro t tl th
      obtain ⟨e,u⟩ := necessary (A t) H t tl th (safe t tl th)
      rw [inactive n t tl th e]
      exact mul_le_mul_of_nonneg_right u (nonneg n)
    linarith only [mul_le_mul_of_nonneg_left hc hz.le,
      mul_le_mul_of_nonneg_right (coeff H.b) (nonneg n)]
  linarith only [step (n+1),h0,h1]

/-- The same explicit progressions work for ANY choice of the final
H suffix in either zero-offset realization. The last identities apply
in each suffix coordinate, with r the reflected preimage. -/
theorem arbitrary_tail_example (s : ℝ) :
    let r := (1/2-s)/2
    (1/8:ℝ) + 5/16 - 2*(23/32) = -1 ∧
    (1/4:ℝ) + 5/8 - 2*(7/16) = 0 ∧
    s+r-2*((s+r)/2) = 0 ∧
    (1/2:ℝ)-2*(7/16)+1 = 5/8 ∧
    1/2-2*((s+r)/2) = r ∧ 1/2-2*r = s := by
  dsimp
  exact ⟨by norm_num,by norm_num,by ring,by norm_num,by ring,by ring⟩

end
end CommonTail
#print axioms CommonTail.necessary
#print axioms CommonTail.first
#print axioms CommonTail.suffix
#print axioms CommonTail.lift_third
#print axioms CommonTail.powers
#print axioms CommonTail.safe_growth
#print axioms CommonTail.arbitrary_tail_example
