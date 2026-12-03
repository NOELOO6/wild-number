import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

namespace WildNumber.ManySquares
open Finset
abbrev V := Fin 52
abbrev Sets := Finset (Finset V)

/-- Sum the weight of the four-sets that contain r. -/
def atVertex (blocks : Sets) (weight : Finset V → Nat) (r : V) : Nat :=
  ∑ s ∈ blocks, if r ∈ s then weight s else 0

theorem count_four_times (blocks : Sets) (four : ∀ s ∈ blocks, s.card=4)
    (weight : Finset V → Nat) :
    ∑ r : V, atVertex blocks weight r = 4 * ∑ s ∈ blocks, weight s := by
  classical
  unfold atVertex
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← four s hs]
  simp [Finset.sum_ite_mem]

theorem rooted_excess_identity (blocks : Sets) (labels : Finset V → Nat)
    (positive : ∀ s ∈ blocks, 1 ≤ labels s) (r : V) :
    atVertex blocks (fun _ => 1) r + atVertex blocks (fun s => labels s - 1) r =
      atVertex blocks labels r := by
  unfold atVertex
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : r ∈ s
  · simp only [h,if_true]
    have := positive s hs
    omega
  · simp [h]

private theorem pairs_at (blocks : Sets) (labels : Finset V → Nat)
    (mult : ∀ s ∈ blocks, 1 ≤ labels s ∧ labels s ≤ 3) (r : V) :
    2 * atVertex blocks (fun s => (labels s).choose 2) r ≤
      3 * atVertex blocks (fun s => labels s - 1) r := by
  unfold atVertex
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  by_cases h : r ∈ s
  · simp only [h,if_true]
    obtain ⟨h₁,h₂⟩ := mult s hs
    generalize labels s = k at *
    have cases : k=1 ∨ k=2 ∨ k=3 := by omega
    rcases cases with rfl | rfl | rfl <;> decide
  · simp [h]

/-- A K52 coloring has 1,275 four-set labels through each vertex.
More than 9,724 alternating squares force a deletion with at most 775
distinct rooted triples. Each alternating square is counted per color pair. -/
theorem few_rooted_of_many_squares (blocks : Sets) (four : ∀ s ∈ blocks, s.card=4)
    (labels : Finset V → Nat) (mult : ∀ s ∈ blocks, 1 ≤ labels s ∧ labels s ≤ 3)
    (load : ∀ r, atVertex blocks labels r=1275)
    (many : 9725 ≤ ∑ s ∈ blocks, (labels s).choose 2) :
    ∃ r, atVertex blocks (fun _ => 1) r ≤ 775 := by
  by_contra allLarge
  have localCap (r : V) : atVertex blocks (fun s => (labels s).choose 2) r ≤ 748 := by
    have m : ¬ atVertex blocks (fun _ => 1) r ≤ 775 := fun h => allLarge ⟨r,h⟩
    have e := rooted_excess_identity blocks labels (fun s hs => (mult s hs).1) r
    have q := pairs_at blocks labels mult r
    have l := load r
    omega
  have bound := Finset.sum_le_sum (s := (univ : Finset V)) (fun r _ => localCap r)
  rw [count_four_times blocks four] at bound
  norm_num at bound
  omega

theorem few_rooted_of_many_repetitions (blocks : Sets) (four : ∀ s ∈ blocks, s.card=4)
    (labels : Finset V → Nat) (positive : ∀ s ∈ blocks, 1 ≤ labels s)
    (load : ∀ r, atVertex blocks labels r=1275)
    (many : 6488 ≤ ∑ s ∈ blocks, (labels s-1)) :
    ∃ r, atVertex blocks (fun _ => 1) r ≤ 775 := by
  by_contra allLarge
  have localCap (r : V) : atVertex blocks (fun s => labels s-1) r ≤ 499 := by
    have m : ¬ atVertex blocks (fun _ => 1) r ≤ 775 := fun h => allLarge ⟨r,h⟩
    have e := rooted_excess_identity blocks labels positive r
    have l := load r
    omega
  have bound := Finset.sum_le_sum (s := (univ : Finset V)) (fun r _ => localCap r)
  rw [count_four_times blocks four] at bound
  norm_num at bound
  omega

/-- The same count at any prescribed lower bound for the local number of
distinct rooted triples. In particular one can use its minimum over deletions. -/
theorem square_cap_at_minimum (blocks : Sets) (four : ∀ s ∈ blocks, s.card=4)
    (labels : Finset V → Nat) (mult : ∀ s ∈ blocks, 1 ≤ labels s ∧ labels s ≤ 3)
    (load : ∀ r, atVertex blocks labels r=1275) (m : Nat)
    (minimum : ∀ r, m ≤ atVertex blocks (fun _ => 1) r) :
    4 * (∑ s ∈ blocks, (labels s).choose 2) ≤ 52 * (3*(1275-m)/2) := by
  have localCap (r : V) : atVertex blocks (fun s => (labels s).choose 2) r ≤ 3*(1275-m)/2 := by
    have e := rooted_excess_identity blocks labels (fun s hs => (mult s hs).1) r
    have q := pairs_at blocks labels mult r
    have l := load r
    have h := minimum r
    omega
  have bound := Finset.sum_le_sum (s := (univ : Finset V)) (fun r _ => localCap r)
  rw [count_four_times blocks four] at bound
  simpa using bound

end WildNumber.ManySquares
