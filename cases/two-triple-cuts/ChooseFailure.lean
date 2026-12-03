import RepairDistribution

namespace WildSieve.ChooseFailure
open Finset WildSieve.RepairDistribution

/-- A layout with one surviving obstruction consumes only one unit of the
two-unit target. Charge that unit to its color if the failure is excluded. -/
theorem witness {α : Type*} [DecidableEq α] (layouts excluded : Finset α)
    (charge : α → ℕ) (price : (∑ x ∈ layouts, charge x) + excluded.card < 2*layouts.card) :
    ∃ x ∈ layouts, charge x = 0 ∨ (charge x = 1 ∧ x ∉ excluded) := by
  classical
  by_contra! bad
  have each : ∀ x ∈ layouts, 2 ≤ charge x + (if x ∈ excluded then 1 else 0) := by
    intro x hx
    obtain ⟨pos, one⟩ := bad x hx
    split
    · omega
    · rename_i out
      have different : charge x ≠ 1 := fun h => out (one h)
      omega
  have total := Finset.sum_le_sum each
  have bound : (layouts.filter (· ∈ excluded)).card ≤ excluded.card :=
    card_le_card (by intro x hx; exact (mem_filter.mp hx).2)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole] at total
  simp only [Nat.cast_id] at total
  omega

def rows : List (Nat × Nat × Nat × Nat) := [
  (19,94762,3,60), (21,1673,0,72), (23,160512,8,88), (25,80538,3,84),
  (27,4775,0,104), (29,147861,8,124), (31,86982,4,108), (33,25898,1,140),
  (35,149252,10,152), (37,102031,6,132), (39,54480,3,176), (41,156430,12,196),
  (43,118344,8,156), (45,80259,5,216), (47,164786,15,232), (49,133204,11,180),
  (51,100958,8,252)]

def budgets : Bool := Id.run do
  let tab := table 17
  for (n, margin, k, r) in rows do
    let total := weakCount tab n 2 (n*n+1) 0
    let weak := weakCount tab n 2 r 0
    if 1000000*(k*total + (n-k)*weak) ≥ 2*margin*pairings (n+1) then return false
  return true

theorem all_budgets : budgets = true := by native_decide

#print axioms witness
#print axioms all_budgets
end WildSieve.ChooseFailure
