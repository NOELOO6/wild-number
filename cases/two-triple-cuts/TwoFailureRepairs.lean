import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace WildTwoFailureRepairs
open Finset

/-- A forest component count with no zero gives weight one to a single
failure and weight one half to a pair of failures. -/
theorem two_failure_mass {I : Type*} (space : Finset I) (Y : I → ℕ)
    (positive : ∀ x ∈ space, 0 < Y x) :
    3 * space.card ≤ ∑ x ∈ space, ((if Y x = 1 then 2 else if Y x = 2 then 1 else 0) + Y x) := by
  have each : ∀ x ∈ space, 3 ≤ (if Y x = 1 then 2 else if Y x = 2 then 1 else 0) + Y x := by
    intro x hx
    have h := positive x hx
    split <;> (try split) <;> omega
  have total := sum_le_sum each
  simpa [Nat.mul_comm] using total

/-- Three internally connected pieces contributing just two short-side
labels at K51 have exactly one of the two listed size profiles. -/
theorem three_component_profiles (a b c : ℕ) (low : 3 ≤ a) (order : a ≤ b)
    (large : 9 ≤ c) (total : a+b+c=17)
    (root_parity : a%2+b%2+c%2=1) :
    (a,b,c) = (3,4,10) ∨ (a,b,c) = (4,4,9) := by
  rcases (show (a=3 ∧ b=4 ∧ c=10) ∨ (a=4 ∧ b=4 ∧ c=9) by omega) with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp

/-- The bridge-bridge loss is affine in either cell allocation when the
other allocation is fixed. This bounds it by its endpoint values. -/
private theorem affine_ends (s t low high x : ℤ) (hl : low ≤ x) (hr : x ≤ high) :
    s*x+t ≤ max (s*low+t) (s*high+t) := by
  by_cases hs : 0 ≤ s
  · exact (add_le_add_right (mul_le_mul_of_nonneg_left hr hs) _).trans (le_max_right _ _)
  · exact (add_le_add_right (mul_le_mul_of_nonpos_left hl (le_of_not_ge hs)) _).trans (le_max_left _ _)

theorem rectangle_max (f : ℤ → ℤ → ℤ) (L H J K x y a b c d : ℤ)
    (hx : L ≤ x) (hx' : x ≤ H) (hy : J ≤ y) (hy' : y ≤ K)
    (eq : ∀ u v, f u v = a*u*v+b*u+c*v+d) :
    f x y ≤ max (max (f L J) (f L K)) (max (f H J) (f H K)) := by
  have horiz : f x y ≤ max (f L y) (f H y) := by
    simpa only [eq, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm,
      add_assoc, add_comm, add_left_comm] using (affine_ends (a*y+b) (c*y+d) L H x hx hx')
  have vert (u : ℤ) : f u y ≤ max (f u J) (f u K) := by
    simpa only [eq, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm,
      add_assoc, add_comm, add_left_comm] using (affine_ends (a*u+c) (b*u+d) J K y hy hy')
  exact horiz.trans (max_le_max (vert _) (vert _))

theorem premium_upper :
    1000000 * 90275332696437904176301952157 <
      1711 * 52775995262982196594238281250000 := by decide

#print axioms two_failure_mass
#print axioms three_component_profiles
#print axioms rectangle_max
#print axioms premium_upper

end WildTwoFailureRepairs
