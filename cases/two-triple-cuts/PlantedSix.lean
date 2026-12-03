import PlantedRootRepairs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WildPlantedSix
open Finset

/-- A positive summand in the mass estimate gives space to choose a
triple away from every charged bridge incidence. -/
theorem choose_source (y v : ℕ) (weight : 2*y + v < 4) :
    (y = 0 ∧ v ≤ 3) ∨ (y = 1 ∧ v ≤ 1) := by omega

/-- For a singleton label, the stronger charge leaves every exterior
triple free of the charged incidences whenever the extra color fails. -/
theorem choose_two_frames (y v : ℕ) (weight : y + v < 2) :
    (y = 0 ∧ v ≤ 1) ∨ (y = 1 ∧ v = 0) := by omega

/-- At most one small component forces a disconnected color to have exactly
two components: every component except at most one is counted. -/
theorem small_components {I : Type*} [DecidableEq I] (parts small : Finset I)
    (count : small.card ≤ 1) (large : (parts \ small).card ≤ 1) :
    parts.card ≤ 2 := by
  have h := card_sdiff_add_card_inter parts small
  have k := card_le_card (show parts ∩ small ⊆ small from inter_subset_right)
  omega

/-- Each free row of the chosen triple gives at least two successful
columns. Each of its intrinsic root rows gives at least one. -/
theorem repair_rows (f free marked : ℕ) (hf : f ≤ 3)
    (hfree : 2*(3-f) ≤ free) (hmarked : f ≤ marked) :
    6-f ≤ free+marked := by omega

/-- A chosen collection of initially connected colors can remove at most two
successful exchanges per color in the selected frame. -/
theorem remaining_moves {K M : Type*} [DecidableEq M]
    (repairs : Finset M) (colors : Finset K) (spoiled : K → Finset M)
    (bound : ∀ c ∈ colors, (spoiled c).card ≤ 2) :
    repairs.card - 2*colors.card ≤ (repairs \ colors.biUnion spoiled).card := by
  have h := card_sdiff_add_card_inter repairs (colors.biUnion spoiled)
  have hi := card_le_card (show repairs ∩ colors.biUnion spoiled ⊆ colors.biUnion spoiled from inter_subset_right)
  have hcost : (colors.biUnion spoiled).card ≤ colors.card * 2 := calc
    _ ≤ ∑ c ∈ colors, (spoiled c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ colors, 2 := sum_le_sum bound
    _ = _ := by simp
  omega

theorem unconditional_fraction :
    1000000*18619005754647214842547 > 36336*512408152157076175000000 := by decide

theorem all_three_fractions :
    1000000*194280647438847837978779 > 23697*8198530434513218800000000 ∧
    1000000*1148953149102020221822549 > 12186*94283099996902016200000000 ∧
    1000000*723487261879149579871 > 675*1071398863601159275000000 := by decide

#print axioms choose_source
#print axioms small_components
#print axioms repair_rows
#print axioms remaining_moves
#print axioms all_three_fractions
end WildPlantedSix
