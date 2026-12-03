import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

namespace WildTransversalFrame

private theorem singleton_side (h : Fin 3 → Bool) :
    (∀ i j, h i = h j) ∨ ∃ k, ∀ j, h j = h k → j = k := by
  revert h
  decide

/-- A new block is closed if it is a union of full opened classes. -/
def Closed {V I : Type*} (r : Setoid V) (port : I → V) (group : I → Fin 3)
    (k : Fin 3) : Prop :=
  ∀ i j, r.r (port i) (port j) → group i = k → group j = k

theorem three_blocks_connected_iff {V I : Type*} (r : Setoid V)
    (port : I → V) (group : I → Fin 3) (rep : Fin 3 → I)
    (covers : ∀ k, group (rep k) = k) (anchor : V → I)
    (touch : ∀ x, r.r x (port (anchor x))) :
    (∀ cut : V → Bool, (∀ x y, r.r x y → cut x = cut y) →
      (∀ i j, group i = group j → cut (port i) = cut (port j)) →
      ∀ x y, cut x = cut y) ↔ ∀ k, ¬ Closed r port group k := by
  constructor
  · intro hc k hk
    let cut (x : V) := decide (group (anchor x) = k)
    have refines (i j : I) (h : r.r (port i) (port j)) :
        (group i = k ↔ group j = k) := ⟨hk i j h, hk j i (r.symm h)⟩
    have along (x y : V) (h : r.r x y) : cut x = cut y := by
      have h' := refines _ _ (r.trans (r.symm (touch x)) (r.trans h (touch y)))
      simp only [cut, h']
    have socket (i : I) : cut (port i) = decide (group i = k) := by
      have e := refines _ _ (touch (port i))
      simp [cut, e]
    have same (i j : I) (eq : group i = group j) : cut (port i) = cut (port j) := by
      rw [socket, socket, eq]
    have distinct : ∀ m : Fin 3, ∃ l : Fin 3, l ≠ m := by decide
    obtain ⟨l, h⟩ := distinct k
    have falseEq := hc cut along same (port (rep k)) (port (rep l))
    simp [socket, covers, h] at falseEq
  · intro opened cut along grouped
    let h (k : Fin 3) := cut (port (rep k))
    have socket (i : I) : cut (port i) = h (group i) :=
      grouped _ _ (covers (group i)).symm
    rcases singleton_side h with constant | ⟨k, alone⟩
    · intro x y
      exact (along _ _ (touch x)).trans ((socket _).trans
        ((constant _ _).trans ((socket _).symm.trans (along _ _ (touch y)).symm)))
    · exfalso
      apply opened k
      intro i j equiv ik
      apply alone
      rw [← ik, ← socket, ← socket]
      exact (along _ _ equiv).symm

/-- Polarizing the quadratic price gives the sharp two-heavy-row estimate. -/
theorem opaque_incidence_bound (a b : Int) :
    10 * a * b + 5 * b ^ 2 ≤ (a + 3 * b)^2 := by
  nlinarith [sq_nonneg (a - 2*b)]

#print axioms three_blocks_connected_iff
#print axioms opaque_incidence_bound

end WildTransversalFrame
