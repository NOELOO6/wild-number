import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace WildNumber.JointRootSelection

open Finset
abbrev V := Fin 52

/-- The bound on a marked type may enclose different local parameter boxes
for different roots. Only its sum over the 52 roots is needed. -/
theorem negative_root_of_pair_envelopes {P : Type*} (pairs : Finset P)
    (localCost envelope : V → P → ℚ)
    (major : ∀ r p, p ∈ pairs → localCost r p ≤ envelope r p)
    (average : (∑ p ∈ pairs, ∑ r, envelope r p) < 0) :
    ∃ r, ∑ p ∈ pairs, localCost r p < 0 := by
  by_contra! h
  have nonneg := Finset.sum_nonneg (s := (univ : Finset V)) (fun r _ => h r)
  have upper : (∑ r : V, ∑ p ∈ pairs, localCost r p) ≤
      ∑ r : V, ∑ p ∈ pairs, envelope r p :=
    sum_le_sum (fun r _ => sum_le_sum (fun p hp => major r p hp))
  rw [Finset.sum_comm] at average
  linarith

/-- A shared distribution of actual root boxes allows a transportation
potential. Its box offset may depend on the unmarked pair type. -/
theorem two_way_envelope {P B : Type*} (pairs : Finset P)
    (box : V → B) (cost env : V → P → ℚ) (offset : B → P → ℚ)
    (major : ∀ r p, p ∈ pairs → cost r p - offset (box r) p ≤ env r p)
    (total : (∑ p ∈ pairs, ∑ r, offset (box r) p) +
      (∑ p ∈ pairs, ∑ r, env r p) < 0) :
    ∃ r, ∑ p ∈ pairs, cost r p < 0 := by
  apply negative_root_of_pair_envelopes pairs cost (fun r p => offset (box r) p + env r p)
  · intro r p hp
    linarith [major r p hp]
  · simpa only [sum_add_distrib] using total

/-- A state-dependent positive multiplier can be used before taking envelopes. -/
theorem unscale {P : Type*} (pairs : Finset P) (cost : V → P → ℚ)
    (scale : V → ℚ) (pos : ∀ r, 0 < scale r)
    (negative : ∃ r, ∑ p ∈ pairs, scale r * cost r p < 0) :
    ∃ r, ∑ p ∈ pairs, cost r p < 0 := by
  obtain ⟨r,hr⟩ := negative
  have h : scale r * (∑ p ∈ pairs, cost r p) < 0 := by
    simpa only [Finset.mul_sum] using hr
  refine ⟨r, lt_of_not_ge (fun nonneg => ?_)⟩
  exact (not_lt_of_ge (mul_nonneg (pos r).le nonneg)) h

/-- The total of any weight over the roots outside marked six-sets. -/
theorem six_avoid_incidence (sets : Finset (Finset V))
    (w : Finset V → ℕ) (six : ∀ S ∈ sets, S.card = 6) :
    ∑ r : V, ∑ S ∈ sets, (if r ∈ S then 0 else w S) = 46 * ∑ S ∈ sets, w S := by
  classical
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro S hS
  have eq (r : V) : (if r ∈ S then 0 else w S) =
      (if r ∈ (univ \ S : Finset V) then w S else 0) := by
    by_cases h : r ∈ S <;> simp [h]
  simp_rw [eq]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_sdiff (subset_univ S)]
  simp [six S hS, Fintype.card_fin]

#print axioms negative_root_of_pair_envelopes
#print axioms two_way_envelope
#print axioms unscale
#print axioms six_avoid_incidence
end WildNumber.JointRootSelection
