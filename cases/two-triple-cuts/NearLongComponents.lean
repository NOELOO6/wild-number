import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace WildSieve.NearLongComponents
open Finset

/-- On a short-cut-free set of layouts, a failed long-component threshold
    spends at least the threshold in the summed component count. -/
theorem count_below {α : Type*} (layouts : Finset α) (charge : α → ℕ) (k : ℕ) :
    k * layouts.card ≤ k * (layouts.filter (fun a => charge a < k)).card +
      ∑ a ∈ layouts, charge a := by
  classical
  let good := layouts.filter (fun a => charge a < k)
  let bad := layouts.filter (fun a => ¬ charge a < k)
  have split : good.card + bad.card = layouts.card :=
    Finset.filter_card_add_filter_neg_card_eq_card _
  have bound : k * bad.card ≤ ∑ a ∈ layouts, charge a := calc
    k * bad.card = ∑ _ ∈ bad, k := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ bad, charge a := by
      apply Finset.sum_le_sum
      intro a ha
      exact Nat.le_of_not_gt (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a ∈ layouts, charge a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
  change k * layouts.card ≤ k * good.card + _
  rw [← split, Nat.mul_add]
  exact Nat.add_le_add_left bound _

/-- Disjoint color components partition the triple blocks. At most one can
    contain more than half. Thus counting the small components pays for all
    components in excess of one, including when there is no large component. -/
theorem components_minus_one {α : Type*} (components : Finset α) (blocks : α → ℕ)
    (t : ℕ) (total : ∑ c ∈ components, blocks c = t) :
    components.card - 1 ≤ (components.filter (fun c => 2 * blocks c ≤ t)).card := by
  classical
  let big := components.filter (fun c => ¬ 2 * blocks c ≤ t)
  have unique : big.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hn
    have sub : ({a,b} : Finset α) ⊆ components := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp hb).1
    have mass := Finset.sum_le_sum_of_subset_of_nonneg (f := blocks) sub (by simp)
    simp [hn, total] at mass
    have aa := (Finset.mem_filter.mp ha).2
    have bb := (Finset.mem_filter.mp hb).2
    change ¬ 2 * blocks a ≤ t at aa
    change ¬ 2 * blocks b ≤ t at bb
    omega
  have split : (components.filter (fun c => 2 * blocks c ≤ t)).card + big.card = components.card :=
    Finset.filter_card_add_filter_neg_card_eq_card _
  omega


/-- Each changed near-perfect matching contributes at most its number of ordinary edges
    to the union of old and new forbidden triples. -/
theorem redraw_bound {α ι : Type*} [DecidableEq α] (old current : Finset α)
    (changed : Finset ι) (rows : ι → Finset α) (edges : ℕ)
    (covered : current ⊆ old ∪ changed.biUnion rows)
    (perColor : ∀ i ∈ changed, (rows i).card ≤ edges) :
    current.card ≤ old.card + changed.card * edges := by
  exact (card_le_card covered).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le_card_mul changed rows edges perColor) _))

theorem nine_changes {α ι : Type*} [DecidableEq α] (old current : Finset α)
    (changed : Finset ι) (rows : ι → Finset α)
    (covered : current ⊆ old ∪ changed.biUnion rows)
    (perColor : ∀ i ∈ changed, (rows i).card ≤ 25)
    (steiner : old.card = 425) (nine : changed.card ≤ 9) :
    current.card ≤ 650 := by
  have h := redraw_bound old current changed rows 25 covered perColor
  omega

#print axioms redraw_bound
#print axioms nine_changes

#print axioms count_below
#print axioms components_minus_one
end WildSieve.NearLongComponents
