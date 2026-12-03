import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WildSieve.SixSetCycles
open Finset

/-- On a matching-closed six-set, the t closing colors occupy 3t
distinct internal edges. Each intrinsic triple in the set uses one of
the remaining edges, and a labeled edge determines that triple. -/
theorem local_charge (t a spoiled : ℕ) (pos : 1 ≤ t) (max : t ≤ 5)
    (space : a + 3*t ≤ 15) (partition : a ≤ 2*spoiled) :
    6*(t.choose 2) + 5*(t-1) + t*a ≤ 2*(10*(t-1)+spoiled) := by
  have ht : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases ht with h|h|h|h|h <;> subst t <;> norm_num [Nat.choose] at * <;> omega

/-- The same bound sums on any specified family of ordinary closed six-sets. -/
theorem cycle_budget {ι : Type*} (s : Finset ι) (t a spoiled : ι → ℕ)
    (pos : ∀ i ∈ s, 1 ≤ t i) (max : ∀ i ∈ s, t i ≤ 5)
    (space : ∀ i ∈ s, a i + 3*t i ≤ 15)
    (partition : ∀ i ∈ s, a i ≤ 2*spoiled i) :
    6*(∑ i ∈ s, (t i).choose 2) + 5*(∑ i ∈ s, (t i-1)) + (∑ i ∈ s, t i*a i) ≤
      2*(∑ i ∈ s, (10*(t i-1)+spoiled i)) := by
  simpa only [Finset.mul_sum, Finset.sum_add_distrib, Nat.mul_add] using
    Finset.sum_le_sum (s := s) (fun i hi =>
      local_charge (t i) (a i) (spoiled i) (pos i hi) (max i hi) (space i hi) (partition i hi))

#print axioms cycle_budget
end WildSieve.SixSetCycles
