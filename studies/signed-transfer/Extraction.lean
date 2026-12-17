-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026
/-!
Finite alteration in the signed-memory transfer. A Boolean selection on
[0,N) and a layer number for each selected point are arbitrary. Count bad
progressions by starting point and positive difference. There is no
assumption of freeness for the original selection.
-/
set_option autoImplicit false
namespace Transfer

def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + (f n).toNat

def Free (f : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → f a = true → f (a+d) = true → f (a+d+d) = true → False

def triple (s : Nat → Bool) (c : Nat → Nat) (N a j : Nat) : Bool :=
  let m := a + (j+1)
  let u := m + (j+1)
  decide (u < N) && s a && s m && s u && decide (c a = c m) && decide (c m = c u)

def rows (s : Nat → Bool) (c : Nat → Nat) (N a : Nat) : Nat :=
  count (triple s c N a) N

def bad (s : Nat → Bool) (c : Nat → Nat) (N : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bad s c N n + rows s c N n

def keep (s : Nat → Bool) (c : Nat → Nat) (N i : Nat) : Bool :=
  decide (i < N) && s i && decide (rows s c N i = 0)

theorem positive {f : Nat → Bool} {i n : Nat} (h : i < n) (ok : f i = true) :
    0 < count f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases e : i = n
    · subst n
      simp [ok]
    · have := ih (by omega)
      omega

theorem alteration (s : Nat → Bool) (c : Nat → Nat) (N n : Nat) (hn : n ≤ N) :
    count s n ≤ count (keep s c N) n + bad s c N n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h := ih (by omega)
    have localCost : (s n).toNat ≤ (keep s c N n).toNat + rows s c N n := by
      by_cases hz : rows s c N n = 0
      · have hn' : n < N := hn
        simp [keep, hn', hz]
      · cases s n <;> simp [Bool.toNat] <;> omega
    rw [count, count, bad]
    omega

def layer (f : Nat → Bool) (c : Nat → Nat) (k i : Nat) : Bool :=
  f i && decide (c i = k)

theorem free_layer (s : Nat → Bool) (c : Nat → Nat) (N k : Nat) :
    Free (layer (keep s c N) c k) := by
  intro a d hd ha hm hu
  simp only [layer, keep, Bool.and_eq_true, decide_eq_true_eq] at ha hm hu
  obtain ⟨⟨⟨_,sa⟩,hz⟩,ca⟩ := ha
  obtain ⟨⟨⟨_,sm⟩,_⟩,cm⟩ := hm
  obtain ⟨⟨⟨lt,su⟩,_⟩,cu⟩ := hu
  have yes : triple s c N a (d-1) = true := by
    have he : d-1+1=d := by omega
    simp [triple, he, lt, sa, sm, su, ca, cm, cu]
  have hh : 0 < rows s c N a := positive (by omega : d-1 < N) yes
  omega

def below (f : Nat → Bool) (c : Nat → Nat) (k i : Nat) : Bool :=
  f i && decide (c i < k)

theorem split (f : Nat → Bool) (c : Nat → Nat) (k n : Nat) :
    count (below f c (k+1)) n = count (below f c k) n + count (layer f c k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, count, count, ih]
    have step : (below f c (k+1) n).toNat =
        (below f c k n).toNat + (layer f c k n).toNat := by
      by_cases p : c n < k
      · simp [below, layer, p, show c n < k+1 by omega, show c n ≠ k by omega]
      · by_cases q : c n = k
        · simp [below, layer, q]
        · simp [below, layer, p, q, show ¬c n < k+1 by omega]
    omega

theorem largest (f : Nat → Bool) (c : Nat → Nat) (n k : Nat) (hk : 0 < k) :
    ∃ j < k, count (below f c k) n ≤ k * count (layer f c j) n := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [split]
    by_cases h : k = 0
    · subst k
      clear ih
      have z : count (below f c 0) n = 0 := by
        induction n with
        | zero => rfl
        | succ i hi => rw [count,hi]; simp [below]
      exact ⟨0, by decide, by simp [z]⟩
    obtain ⟨j,hj,hc⟩ := ih (by omega)
    by_cases le : count (layer f c k) n ≤ count (layer f c j) n
    · exact ⟨j,by omega,by rw [Nat.succ_mul]; omega⟩
    · have mul := Nat.mul_le_mul_left k (Nat.le_of_not_ge le)
      exact ⟨k,by omega,by rw [Nat.succ_mul]; omega⟩

/-- The output is supported on the original selection in one layer,
and has no nonconstant three-term progression, even as a subset of ℕ. -/
theorem extraction (s : Nat → Bool) (c : Nat → Nat) (N L : Nat) (hL : 0 < L)
    (range : ∀ i, i < N → s i = true → c i < L) :
    ∃ j < L, ∃ f : Nat → Bool, Free f ∧
      (∀ i, f i = true → i < N ∧ s i = true ∧ c i = j) ∧
      count s N ≤ L * count f N + bad s c N N := by
  obtain ⟨j,hj,hm⟩ := largest (keep s c N) c N L hL
  have all : below (keep s c N) c L = keep s c N := by
    funext i
    by_cases h : keep s c N i = true
    · have h' := h
      simp only [keep, Bool.and_eq_true, decide_eq_true_eq] at h'
      simp [below, h, range i h'.1.1 h'.1.2]
    · simp [below, Bool.eq_false_iff.mpr h]
  rw [all] at hm
  refine ⟨j,hj,_,free_layer s c N j,?_,?_⟩
  · intro i hi
    simp only [layer,keep,Bool.and_eq_true,decide_eq_true_eq] at hi
    exact ⟨hi.1.1.1,hi.1.1.2,hi.2⟩
  · have := alteration s c N N (Nat.le_refl _)
    omega

#print axioms alteration
#print axioms free_layer
#print axioms largest
#print axioms extraction
end Transfer
