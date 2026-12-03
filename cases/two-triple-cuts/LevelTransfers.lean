import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WildLevelTransfers
open Finset

/-- Summing over the integer levels counts the truncated cost of each tuple. -/
theorem level_count {I : Type*} [DecidableEq I] (space : Finset I)
    (dist : I → ℕ) (height : ℕ) :
    (∑ k ∈ range height, (space.filter (fun x => k < dist x)).card)
      = ∑ x ∈ space, min (dist x) height := by
  induction height with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih]
    have counted : (space.filter (fun x => h < dist x)).card =
        ∑ x ∈ space, (if h < dist x then 1 else 0) := by
      simp
    rw [counted, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    split <;> omega

/-- Every joint upper level set injects into both marginal upper level sets. -/
theorem level_upper_bound {I : Type*} [DecidableEq I] (space : Finset I)
    (f g : I → ℕ) (height : ℕ) (caps : ∀ x ∈ space, min (f x) (g x) ≤ height) :
    (∑ x ∈ space, min (f x) (g x)) ≤
    ∑ k ∈ range height, min (space.filter (fun x => k < f x)).card
                              (space.filter (fun x => k < g x)).card := by
  have truncate : (∑ x ∈ space, min (f x) (g x)) =
      ∑ x ∈ space, min (min (f x) (g x)) height :=
    sum_congr rfl (fun x hx => (Nat.min_eq_left (caps x hx)).symm)
  rw [truncate, ← level_count]
  apply sum_le_sum
  intro k hk
  apply le_min
  · apply card_le_card
    intro x hx
    have pair := mem_filter.mp hx
    exact mem_filter.mpr ⟨pair.1, (lt_min_iff.mp pair.2).1⟩
  · apply card_le_card
    intro x hx
    have pair := mem_filter.mp hx
    exact mem_filter.mpr ⟨pair.1, (lt_min_iff.mp pair.2).2⟩

theorem price_comparison :
    1000000 * 1755497428510091855972754126350296904662204091 <
      144938 * 12112120868526325285839190950098867728000000000 := by decide

#print axioms level_count
#print axioms level_upper_bound
#print axioms price_comparison
end WildLevelTransfers
