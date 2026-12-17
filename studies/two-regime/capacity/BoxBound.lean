import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
A reflection obstruction for Cartesian pieces of a Behrend construction.
The three clauses of Mid include the two wrap directions for odd modulus.
-/
namespace BoxBound

variable {n d : ℕ}
abbrev D (n : ℕ) := Fin (2*n+1)
abbrev Word (n d : ℕ) := Fin d → D n

def Mid (x y z : D n) : Prop :=
  x.val + z.val = 2*y.val ∨ x.val + z.val = 2*y.val + (2*n+1) ∨
  x.val + z.val + (2*n+1) = 2*y.val

private def offset (a x : D n) : ℕ :=
  if a.val ≤ x.val then x.val - a.val else (2*n+1) + x.val - a.val

def fold (a x : D n) : Fin (n+1) :=
  ⟨min (offset a x) (2*n+1 - offset a x), by
    unfold offset
    split <;> omega⟩

theorem collision (a x z : D n) (h : fold a x = fold a z) :
    x = z ∨ Mid x a z := by
  have hv := congrArg Fin.val h
  change min (offset a x) (2*n+1 - offset a x) =
         min (offset a z) (2*n+1 - offset a z) at hv
  have h1 : offset a x = offset a z ∨ offset a x + offset a z = 2*n+1 := by
    have hx : offset a x ≤ 2*n := by unfold offset; split <;> omega
    have hz : offset a z ≤ 2*n := by unfold offset; split <;> omega
    omega
  unfold Mid
  rw [Fin.ext_iff]
  by_cases hxx : a.val ≤ x.val <;> by_cases hzz : a.val ≤ z.val <;>
    simp only [offset, hxx, hzz, ite_true, ite_false] at h1 <;> omega

def Mem (B : Fin d → Finset (D n)) (x : Word n d) : Prop :=
  ∀ i, x i ∈ B i

noncomputable def score (h : Fin d → D n → ℝ) (x : Word n d) : ℝ :=
  ∑ i, h i (x i)

theorem collision_midpoint (B : Fin d → Finset (D n))
    (h : Fin d → D n → ℝ) (a x z : Word n d)
    (hm : Mem B a) (hx : Mem B x) (hz : Mem B z)
    (ha : ∀ i t, t ∈ B i → h i t ≤ h i (a i))
    (he : ∀ i, fold (a i) (x i) = fold (a i) (z i)) :
    ∃ y : Word n d, Mem B y ∧ (∀ i, Mid (x i) (y i) (z i)) ∧
      score h x + score h z ≤ score h y + score h y := by
  let y : Word n d := fun i => if x i = z i then x i else a i
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    dsimp [y]
    split
    · exact hx i
    · exact hm i
  · intro i
    dsimp [y]
    split
    · rename_i e
      exact Or.inl (by rw [e]; exact (two_mul _).symm)
    · rename_i e
      exact (collision _ _ _ (he i)).resolve_left e
  · unfold score
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    dsimp [y]
    split
    · rename_i e
      exact le_of_eq (by rw [e])
    · exact add_le_add (ha i _ (hx i)) (ha i _ (hz i))

theorem box_bound (A : Finset (Word n d))
    (B : Fin d → Finset (D n)) (h : Fin d → D n → ℝ)
    (hc : ∀ x ∈ A, Mem B x)
    (hs : ∀ x ∈ A, ∀ z ∈ A, x ≠ z → ∀ y, Mem B y →
       (∀ i, Mid (x i) (y i) (z i)) →
         score h y + score h y < score h x + score h z) :
    A.card ≤ (n+1)^d := by
  classical
  by_cases emp : A.Nonempty
  · obtain ⟨x₀, hx₀⟩ := emp
    have maxes : ∀ i, ∃ t ∈ B i, ∀ s ∈ B i, h i s ≤ h i t :=
      fun i => Finset.exists_max_image (B i) (h i) ⟨x₀ i, hc x₀ hx₀ i⟩
    choose a hm ha using maxes
    let f : ↥A → (Fin d → Fin (n+1)) := fun x i => fold (a i) (x.val i)
    have inj : Function.Injective f := by
      intro x z eq
      apply Subtype.ext
      by_contra ne
      obtain ⟨y, hmy, he, hy⟩ := collision_midpoint B h a x.val z.val hm
        (hc _ x.property) (hc _ z.property) ha (fun i => congrFun eq i)
      exact (not_lt.mpr hy) (hs _ x.property _ z.property ne y hmy he)
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj
  · simp [Finset.not_nonempty_iff_eq_empty.mp emp]

theorem cover_bound {k : ℕ} (A : Finset (Word n d))
    (B : Fin k → Fin d → Finset (D n)) (h : Fin k → Fin d → D n → ℝ)
    (cover : ∀ x ∈ A, ∃ j, Mem (B j) x)
    (strict : ∀ j, ∀ x ∈ A, Mem (B j) x → ∀ z ∈ A, Mem (B j) z → x ≠ z →
      ∀ y, Mem (B j) y → (∀ i, Mid (x i) (y i) (z i)) →
        score (h j) y + score (h j) y < score (h j) x + score (h j) z) :
    A.card ≤ k * (n+1)^d := by
  classical
  let piece (j : Fin k) := A.filter (Mem (B j))
  have sub : A ⊆ Finset.univ.biUnion piece := by
    intro x hx
    obtain ⟨j,hj⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hx,hj⟩⟩
  have each : ∀ j, (piece j).card ≤ (n+1)^d := by
    intro j
    apply box_bound (piece j) (B j) (h j)
    · exact fun _ hx => (Finset.mem_filter.mp hx).2
    · intro x hx z hz
      exact strict j x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
        z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  calc
    _ ≤ (Finset.univ.biUnion piece).card := Finset.card_le_card sub
    _ ≤ ∑ j, (piece j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin k, (n+1)^d := Finset.sum_le_sum (fun j _ => each j)
    _ = _ := by simp

/-- A separable minorant may touch an arbitrary set of selected endpoints.
The height need only dominate the minorant at the possible midpoints. -/
theorem envelope_bound {k : ℕ} (A : Finset (Word n d))
    (H : Word n d → ℝ) (h : Fin k → Fin d → D n → ℝ)
    (dom : ∀ j y, score (h j) y ≤ H y)
    (touch : ∀ x ∈ A, ∃ j, H x = score (h j) x)
    (strict : ∀ x ∈ A, ∀ z ∈ A, x ≠ z →
      ∀ y, (∀ i, Mid (x i) (y i) (z i)) →
        H y + H y < H x + H z) :
    A.card ≤ k * (n+1)^d := by
  classical
  let piece (j : Fin k) := A.filter (fun x => H x = score (h j) x)
  have sub : A ⊆ Finset.univ.biUnion piece := by
    intro x hx
    obtain ⟨j, hj⟩ := touch x hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hx, hj⟩⟩
  have each : ∀ j, (piece j).card ≤ (n+1)^d := by
    intro j
    apply box_bound (piece j) (fun _ => Finset.univ) (h j)
    · exact fun _ _ _ => Finset.mem_univ _
    · intro x hx z hz hne y _ mid
      obtain ⟨hxA, hxt⟩ := Finset.mem_filter.mp hx
      obtain ⟨hzA, hzt⟩ := Finset.mem_filter.mp hz
      have lt := strict x hxA z hzA hne y mid
      rw [hxt, hzt] at lt
      exact lt_of_le_of_lt (add_le_add (dom j y) (dom j y)) lt
  calc
    _ ≤ (Finset.univ.biUnion piece).card := Finset.card_le_card sub
    _ ≤ ∑ j, (piece j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin k, (n+1)^d := Finset.sum_le_sum (fun j _ => each j)
    _ = _ := by simp

#print axioms collision
#print axioms collision_midpoint
#print axioms box_bound
#print axioms cover_bound
#print axioms envelope_bound
end BoxBound
