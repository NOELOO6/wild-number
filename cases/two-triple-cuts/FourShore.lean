import RepairDistribution

namespace WildSieve.FourShore
open Finset WildSieve.RepairDistribution

/-- In the absence of a winner every short-free layout has at least one
component on the smaller side. Charging a three-triple component twice
leaves only the layouts with a unique larger obstruction at charge one. -/
theorem mass {α : Type*} (layouts : Finset α) (three larger : α → ℕ)
    (failure : ∀ x ∈ layouts, 1 ≤ three x + larger x) :
    2*layouts.card ≤ (∑ x ∈ layouts, (2*three x + larger x)) +
      (layouts.filter (fun x => three x = 0 ∧ larger x = 1)).card := by
  classical
  have each : ∀ x ∈ layouts, 2 ≤ (2*three x + larger x) +
      (if three x = 0 ∧ larger x = 1 then 1 else 0) := by
    intro x hx
    have h := failure x hx
    split <;> omega
  have total := Finset.sum_le_sum each
  simpa [Finset.sum_add_distrib, Nat.mul_comm] using total

theorem small_repair_count :
    weakCount (table 17) 51 4 450 456 = 722504241038375674774511616000 := by native_decide

theorem small_repair_budget :
    1000*51*722504241038375674774511616000 < 13*pairings 52 := by decide

#print axioms mass
#print axioms small_repair_count
#print axioms small_repair_budget
end WildSieve.FourShore
