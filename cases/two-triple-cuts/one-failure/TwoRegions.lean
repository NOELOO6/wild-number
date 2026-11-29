import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace WildSieve.TwoRegions
open Finset

/-- A three-set contributes one to the count wholly on either side exactly
    when its intersection has size zero or three. -/
theorem triple_identity (k : Nat) (hk : k ≤ 3) :
    (if k = 0 then 1 else 0) + (if k = 3 then 1 else 0) + k = 1 + k.choose 2 := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- This counts color labels, so different labels may stand for the same triple.
    The two sums on the right and left are the pair and point incidences in S. -/
theorem two_regions {V A : Type*} [DecidableEq V] (labels : Finset A)
    (support : A → Finset V) (S : Finset V)
    (size : ∀ a ∈ labels, (support a).card = 3) :
    (∑ a ∈ labels, if ((support a) ∩ S).card = 0 then 1 else 0) +
    (∑ a ∈ labels, if ((support a) ∩ S).card = 3 then 1 else 0) +
    (∑ a ∈ labels, ((support a) ∩ S).card) =
    labels.card + ∑ a ∈ labels, ((support a) ∩ S).card.choose 2 := by
  classical
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ a ∈ labels, (1 + ((support a) ∩ S).card.choose 2) := by
      apply sum_congr rfl
      intro a ha
      apply triple_identity
      exact (card_le_card inter_subset_left).trans (le_of_eq (size a ha))
    _ = _ := by simp [sum_add_distrib]

/-- One undisturbed component contains a distinguished block. Every other
    component supplies a different nonempty closed side away from it. -/
theorem away_count {A : Type*} [DecidableEq A] (pieces supports : Finset A)
    (center : A) (hcenter : center ∈ pieces)
    (recorded : ∀ a ∈ pieces, a ≠ center → a ∈ supports) :
    pieces.card - 1 ≤ supports.card := by
  rw [← card_erase_of_mem hcenter]
  apply card_le_card
  intro a ha
  exact recorded a (mem_erase.mp ha).2 (mem_erase.mp ha).1

end WildSieve.TwoRegions
