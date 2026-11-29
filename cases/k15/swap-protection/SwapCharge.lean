import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace WildSieve.SwapCharge
open Finset

variable {M C E : Type} [Fintype M] [Fintype C] [Fintype E] [DecidableEq E]

/-- A complete palette uses each available edge once. Signed prices therefore
give an upper bound for the total damage over all legal repairing moves. -/
theorem total (weight : M → ℤ) (miss : C → M → Bool) (edges : C → Finset E)
    (price : E → ℤ) (base : ℤ)
    (cover : ∀ e,∃! c,e∈edges c)
    (row : ∀ c, (∑ m,if miss c m then weight m else 0) ≤ base + ∑ e∈edges c,price e) :
    (∑ m,weight m*((univ.filter (fun c => miss c m = true)).card : ℤ)) ≤
      Fintype.card C*base+∑ e,price e := by
  classical
  have col (m : M) : (∑ c,if miss c m then weight m else 0)=weight m*((univ.filter (fun c => miss c m = true)).card : ℤ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [←sum_congr rfl (fun m _ => col m),sum_comm]
  apply (sum_le_sum (fun c _ => row c)).trans_eq
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  congr 1
  have expand (c : C) : (∑ e∈edges c,price e) = ∑ e : E, if e∈edges c then price e else 0 := by
    rw [←sum_filter]
    simp
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  obtain ⟨c,hc,only⟩ := cover e
  rw [sum_eq_single c (fun d _ ne => if_neg (fun ed => ne (only d ed))) (by simp),if_pos hc]

/-- For a chosen move, its charge is the number of other colors it loses. -/
theorem one_or_fewer (weight : M → ℤ) (losses : M → Nat) (nonneg : ∀ m,0≤weight m)
    (bound : (∑ m,weight m*(losses m : ℤ))<2*∑ m,weight m) :
    ∃ m,0<weight m ∧ losses m≤1 := by
  classical
  by_contra! none
  have h (m : M) : 2*weight m ≤ weight m*(losses m : ℤ) := by
    by_cases pos : 0<weight m
    · have large : (2 : ℤ)≤losses m := by exact_mod_cast none m pos
      simpa [mul_comm] using mul_le_mul_of_nonneg_left large (nonneg m)
    · have z : weight m=0 := le_antisymm (le_of_not_gt pos) (nonneg m)
      simp [z]
  rw [mul_sum] at bound
  exact (not_lt_of_ge (sum_le_sum (fun m _ => h m))) bound

#print axioms total
#print axioms one_or_fewer
end WildSieve.SwapCharge
