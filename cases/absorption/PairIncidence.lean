import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WildSieve.PairIncidence
open Finset

variable {V : Type*} [Fintype V]

/-- For symmetric pair weights with zero diagonal, subtract an arbitrary
    vertex potential from both endpoints and sum the off-diagonal squares. -/
theorem endpoint_potential (g : V → V → ℚ) (symm : ∀ i j, g i j = g j i)
    (diag : ∀ i, g i i = 0) (x : V → ℚ) (t : ℚ) :
    0 ≤ t^2*(∑ i, ∑ j, (g i j)^2) - 4*t*(∑ i, x i*(∑ j, g i j)) +
      2*((Fintype.card V : ℚ)-2)*(∑ i, (x i)^2) + 2*(∑ i, x i)^2 := by
  classical
  have h (i : V) : 4*(x i)^2 ≤ ∑ j : V, (t*g i j-x i-x j)^2 := by
    calc
      4*(x i)^2 = (t*g i i-x i-x i)^2 := by rw [diag]; ring
      _ ≤ _ := single_le_sum (fun j _ => sq_nonneg (t*g i j-x i-x j)) (mem_univ i)
  have pos := sum_le_sum (fun i (_ : i ∈ (univ : Finset V)) => h i)
  have expansion (i j : V) : (t*g i j-x i-x j)^2 =
    t^2*(g i j)^2 - 2*t*(x i*g i j) - 2*t*(x j*g i j) +
    (x i)^2+(x j)^2+2*(x i*x j) := by ring
  have swapped : (∑ i, ∑ j, x j*g i j) = ∑ i, ∑ j, x i*g i j := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [symm j i]))
  simp only [expansion, sum_add_distrib, sum_sub_distrib, ← mul_sum] at pos
  rw [swapped] at pos
  simp only [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at pos
  rw [← sum_mul] at pos
  nlinarith only [pos]

/-- The complete graph's incidence bound, in terms of the row sums of
    arbitrary rational pair weights. Both orders of each pair occur. -/
theorem pair_degree_bound (g : V → V → ℚ) (symm : ∀ i j, g i j = g j i)
    (diag : ∀ i, g i i = 0) (size : 2 < Fintype.card V) :
    2*((Fintype.card V : ℚ)-1)*(∑ i, (∑ j, g i j)^2) ≤
    (∑ i, ∑ j, g i j)^2 +
      ((Fintype.card V : ℚ)-1)*((Fintype.card V : ℚ)-2)*(∑ i, ∑ j, (g i j)^2) := by
  let q : ℚ := Fintype.card V
  let r := fun i => ∑ j, g i j
  let s := ∑ i, r i
  let a := 2*(q-1)
  change 2*(q-1)*(∑ i, (r i)^2) ≤ s^2 + (q-1)*(q-2)*(∑ i, ∑ j, (g i j)^2)
  have qgt : 2 < q := by dsimp [q]; exact_mod_cast size
  have charge := endpoint_potential g symm diag (fun i => a*r i-s) (a*(q-2))
  change 0 ≤ (a*(q-2))^2*(∑ i, ∑ j, (g i j)^2) -
    4*(a*(q-2))*(∑ i, (a*r i-s)*r i) +
    2*(q-2)*(∑ i, (a*r i-s)^2) + 2*(∑ i, (a*r i-s))^2 at charge
  have h1 : (∑ i, (a*r i-s)*r i) = a*(∑ i, (r i)^2)-s^2 := by
    simp_rw [show ∀ i, (a*r i-s)*r i = a*(r i)^2-s*r i by intro i; ring]
    simp only [sum_sub_distrib, ← mul_sum, s, pow_two]
  have h2 : (∑ i, (a*r i-s)^2) = a^2*(∑ i, (r i)^2) - 2*a*s^2 + q*s^2 := by
    simp_rw [show ∀ i, (a*r i-s)^2 = a^2*(r i)^2-(2*a*s)*r i+s^2 by intro i; ring]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    dsimp only [s, q]; ring
  have h3 : (∑ i, (a*r i-s)) = (a-q)*s := by
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    dsimp only [s, q]; ring
  rw [h1, h2, h3] at charge
  dsimp only [a] at charge
  have factor : 0 < 4*(q-1)*(q-2) := mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  apply (le_of_mul_le_mul_left (a := 4*(q-1)*(q-2)) · factor)
  linarith only [charge]

/-- In a triple family the pair weights incident to a vertex sum to twice
    its vertex degree. The sum of all row weights is six times the size. -/
theorem triple_disjoint_correction (g : V → V → ℚ) (symm : ∀ i j, g i j = g j i)
    (diag : ∀ i, g i i = 0) (size : 2 < Fintype.card V) (d : V → ℚ) (a G : ℚ)
    (rows : ∀ i, ∑ j, g i j = 2*d i) (total : ∑ i, ∑ j, g i j = 6*a)
    (squares : ∑ i, ∑ j, (g i j)^2 = 2*G) :
    4*((Fintype.card V : ℚ)-1)*((∑ i, (d i)^2)-G) ≤
    18*a^2 + ((Fintype.card V : ℚ)-1)*((Fintype.card V : ℚ)-6)*G := by
  have h := pair_degree_bound g symm diag size
  rw [total, squares] at h
  simp_rw [rows, show ∀ i, (2*d i)^2 = 4*(d i)^2 by intro i; ring] at h
  rw [← mul_sum] at h
  nlinarith only [h]

#print axioms triple_disjoint_correction
end WildSieve.PairIncidence
