import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace WildSieve.ConditionalRepairs
open Finset

/-- A layout with few old failures and many surviving repairs follows from the
joint price. The charge may overcount exchanges. -/
theorem joint_witness {α : Type*} (layouts : Finset α) (gain clean charge old : α → ℕ)
    (k cap t : ℕ) (hk : k ≤ cap) (ceiling : ∀ x ∈ layouts, clean x ≤ cap)
    (cover : ∀ x ∈ layouts, gain x ≤ clean x + charge x)
    (budget : (t*k)*layouts.card + ∑ x ∈ layouts, (t*charge x + (cap-k)*old x) <
      t * ∑ x ∈ layouts, gain x) :
    ∃ x ∈ layouts, old x < t ∧ k < clean x := by
  classical
  by_contra! small
  have h : ∀ x ∈ layouts, t * clean x ≤ t*k + (cap-k)*old x := by
    intro x hx
    by_cases few : old x < t
    · exact (Nat.mul_le_mul_left t (small x hx few)).trans (Nat.le_add_right _ _)
    · have excess := Nat.mul_le_mul_left (cap-k) (Nat.le_of_not_gt few)
      have cap_eq : t*cap = t*k + (cap-k)*t := by
        rw [Nat.mul_comm (cap-k) t, ← Nat.mul_add]
        rw [Nat.add_sub_of_le hk]
      calc
        t*clean x ≤ t*cap := Nat.mul_le_mul_left t (ceiling x hx)
        _ = t*k + (cap-k)*t := cap_eq
        _ ≤ _ := Nat.add_le_add_left excess _
  have total : ∑ x ∈ layouts, t*gain x ≤ ∑ x ∈ layouts, (t*k+(t*charge x+(cap-k)*old x)) := by
    apply Finset.sum_le_sum
    intro x hx
    calc
      t*gain x ≤ t*(clean x+charge x) := Nat.mul_le_mul_left t (cover x hx)
      _ = t*clean x + t*charge x := Nat.mul_add _ _ _
      _ ≤ _ := by have := h x hx; omega
  rw [← Finset.mul_sum] at total
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at total budget
  rw [Nat.mul_comm (t*k) layouts.card] at budget
  exact (Nat.not_lt_of_ge total) budget

/-- The joint K51 budget for at most four old failures and fifty repairs. The population
and charges are supplied by the connected-shore recurrence. -/
theorem four_others_fifty :
    5*49*121689686656999440402245222400000000 +
      50*7174308068604439300588526968504320000 <
      5*77737094082128360868855939072000000000 := by decide

#print axioms joint_witness
#print axioms four_others_fifty
end WildSieve.ConditionalRepairs
