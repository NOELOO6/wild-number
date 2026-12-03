import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WildSieve.DestinationRepairs
open Finset

/-- Shore-specific weights pay for each starting layout on which few repairs
clear the destination cuts of interest. Multiple cut labels may pay for one exchange. -/
theorem weighted_survival {α : Type*} (near : Finset α)
    (repairs clean bill target weight : α → ℕ) (threshold scale : ℕ)
    (prices : ∀ a ∈ near, weight a * (target a - threshold) = scale)
    (cover : ∀ a ∈ near, repairs a ≤ clean a + bill a)
    (surplus : (∑ a ∈ near, weight a * (target a - repairs a + bill a)) < scale*near.card) :
    ∃ a ∈ near, threshold < clean a := by
  classical
  by_contra! blocked
  have localBound : ∀ a ∈ near, scale ≤ weight a * (target a - repairs a + bill a) := by
    intro a ha
    rw [← prices a ha]
    apply Nat.mul_le_mul_left
    have hc := cover a ha
    have hb := blocked a ha
    omega
  have joined := Finset.sum_le_sum localBound
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at joined
  rw [Nat.mul_comm scale near.card] at surplus
  exact (Nat.not_lt_of_ge joined) surplus

/-- The three ratios are in lowest terms after summing the bridge deficit and
bidirectional transfer prices over the ordered color pairs at K51. -/
theorem three_repairs :
    1000000 * 114228342098614792033210268840347671816 <
      64800 * 1763571187897381929032799621008535940625 := by decide
theorem hundred_eighteen :
    1000000 * 61339698381642299282605683476460852864 <
      64800 * 948665415266503760174680767385102278125 := by decide
theorem two_hundred_forty_four :
    1000000 * 1510115996719772529761910702079872 <
      64800 * 23340063032873065296779931443849375 := by decide

#print axioms weighted_survival
#print axioms three_repairs
end WildSieve.DestinationRepairs
