import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace WildCore
open Finset

/-- Sum of centered color scores over equally weighted relabelings. -/
theorem boundSecond {α ι : Type*} [DecidableEq ι]
    (s : Finset α) (c : Finset ι) (f : ι → α → ℚ) (v ρ : ℚ)
    (h : ∀ i ∈ c, ∀ j ∈ c, ∑ x ∈ s, f i x * f j x ≤
      (s.card : ℚ) * (if i = j then v else ρ*v)) :
    ∑ x ∈ s, (∑ i ∈ c, f i x)^2 ≤
      (s.card : ℚ) * c.card * (1+((c.card:ℚ)-1)*ρ) * v := by
  have E : (∑ x ∈ s, (∑ i ∈ c, f i x)^2) =
      ∑ i ∈ c, ∑ j ∈ c, ∑ x ∈ s, f i x * f j x := by
    simp only [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    simp only [mul_comm]
  rw [E]
  calc
    _ ≤ ∑ i ∈ c, ∑ j ∈ c,
        ((if i = j then (s.card:ℚ)*(v-ρ*v) else 0) + (s.card:ℚ)*ρ*v) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      refine (h i hi j hj).trans_eq ?_
      split <;> ring
    _ = ∑ _i ∈ c, ((s.card:ℚ)*(v-ρ*v) + (c.card:ℚ)*((s.card:ℚ)*ρ*v)) := by
      apply sum_congr rfl
      intro i hi
      simp [sum_add_distrib,hi]
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

/-- A shifted square bounds the number of coarse layouts whose split
    costs can cover every candidate. The score here is already centered. -/
theorem shifted {α : Type*} (s b : Finset α) (hb : b ⊆ s) (F : α → ℚ)
    (d u V : ℚ) (hd : 0 ≤ d+u) (hf : ∀ x ∈ b, d ≤ F x)
    (h0 : ∑ x ∈ s, F x = 0) (h2 : ∑ x ∈ s, (F x)^2 ≤ (s.card:ℚ)*V) :
    (b.card:ℚ)*(d+u)^2 ≤ (s.card:ℚ)*(V+u^2) := by
  calc
    _ = ∑ _x ∈ b, (d+u)^2 := by simp
    _ ≤ ∑ x ∈ b, (F x+u)^2 := by
      apply sum_le_sum
      intro x hx
      exact pow_le_pow_left₀ hd (add_le_add_right (hf x hx) _) _
    _ ≤ ∑ x ∈ s, (F x+u)^2 := sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _)
    _ = (∑ x ∈ s, (F x)^2) + (s.card:ℚ)*u^2 := by
      have eq (x : α) : (F x+u)^2 = (F x)^2 + 2*u*F x + u^2 := by ring
      simp only [eq,sum_add_distrib,← mul_sum,h0,mul_zero,add_zero,sum_const,nsmul_eq_mul]
    _ ≤ _ := by linarith only [h2]
end WildCore

namespace WildCore
open Finset

/-- From pairwise estimates to a lower bound on the successful exteriors.
    Here b consists of the good exteriors on which every split fails. -/
theorem countSplits {α ι : Type*} [DecidableEq ι]
    (s g b : Finset α) (c : Finset ι) (f : ι → α → ℚ)
    (v ρ μ lower goal u : ℚ)
    (hsub : b ⊆ s) (hg : lower*s.card ≤ (g.card:ℚ))
    (hmean : ∑ x ∈ s, ∑ i ∈ c, f i x = 0)
    (hpair : ∀ i ∈ c, ∀ j ∈ c, ∑ x ∈ s, f i x*f j x ≤
      (s.card:ℚ)*(if i=j then v else ρ*v))
    (hcost : ∀ x ∈ b, 1-μ ≤ ∑ i ∈ c, f i x)
    (hshift : 0 < 1-μ+u)
    (hgap : (c.card:ℚ)*(1+((c.card:ℚ)-1)*ρ)*v+u^2 ≤
      (lower-goal)*(1-μ+u)^2) :
    goal*s.card ≤ (g.card:ℚ)-b.card := by
  let V := (c.card:ℚ)*(1+((c.card:ℚ)-1)*ρ)*v
  have H : ∑ x ∈ s, (∑ i ∈ c, f i x)^2 ≤ (s.card:ℚ)*V := by
    simpa only [V,mul_assoc] using boundSecond s c f v ρ hpair
  have B := shifted s b hsub (fun x => ∑ i ∈ c, f i x) (1-μ) u V
    hshift.le hcost hmean H
  have L : (b.card:ℚ) ≤ (s.card:ℚ)*(lower-goal) := by
    apply le_of_mul_le_mul_right _ (pow_pos hshift 2)
    rw [mul_assoc]
    exact B.trans (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _))
  linarith only [hg,L]

def gap (n ρ v μ lower goal : ℚ) : Prop :=
  let V := n*(1+(n-1)*ρ)*v
  let u := V/(1-μ)
  0 < 1-μ+u ∧ V+u^2 ≤ (lower-goal)*(1-μ+u)^2

theorem gap23 : gap 23 (13/132) (5104921839265/10838893349320036)
    (1247952/2263261) (251311462551/1469650000000) (25370/1000000) := by
  norm_num [gap]

theorem gap29 : gap 29 (17/224) (180638543321211/556312207473522500)
    (421248/889525) (22592380059473/217298250000000) (7979/1000000) := by
  norm_num [gap]
end WildCore
#print axioms WildCore.countSplits
#print axioms WildCore.gap23
#print axioms WildCore.gap29
