import SparseCyclePairs
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WildNumber.SquareBudget
open Finset

/-! Worst different-color prices for one through eleven ordinary squares.
All 407 square-bearing types are covered by the two regional enclosures. -/
def pricesLow : List Nat := [21241328553741, 21353202609125, 21465919300489, 21578642163116, 21691624995796, 21804979387280, 21918074433928, 22031464453210, 22144826677419, 22256453211674, 22371542731632]
def pricesHigh : List Nat := [21348913028508, 21462884061890, 21577699424491, 21692519829529, 21807601897861, 21923054396169, 22038248678468, 22153738215607, 22269200522088, 22382917045576, 22500116740843]

def valid (row : SparseCyclePairs.Row) : Bool :=
  let (a, _, p, d, s) := row
  let prices := if a = 58650 then pricesLow else pricesHigh
  decide (d+s < 150*p) && prices.zipIdx.all fun (cost,i) =>
    decide (113*cost + (i+1)*1275*(d+s) < 113*d + (i+1)*1275*150*p)

/-- With at most 113 squares, all per-square prices fit the same strict budget. -/
theorem interval_budgets : pricesLow.length = 11 ∧ pricesHigh.length = 11 ∧
    SparseCyclePairs.rows.all valid = true := by decide

/-- A uniform price per square turns individual pair estimates into a bound
on the total moment. The variables use the same normalization as the tables. -/
theorem average_price {ι : Type*} (pairs : Finset ι) (count : pairs.card = 1275)
    (cost sq : ι → ℚ) (base slope single mass : ℚ) (nonneg : 0 ≤ slope)
    (individual : ∀ i ∈ pairs, cost i ≤ base + sq i * slope)
    (total : ∑ i ∈ pairs, sq i ≤ 113)
    (budget : 1275*(base + single) + 113*slope < 1275*150*mass) :
    (∑ i ∈ pairs, cost i) + 1275*single < 1275*150*mass := by
  have h := Finset.sum_le_sum individual
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, count,
      ← Finset.sum_mul] at h
  have small := mul_le_mul_of_nonneg_right total nonneg
  norm_num at h
  linarith

end WildNumber.SquareBudget
