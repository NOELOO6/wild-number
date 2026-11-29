import PartitionMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace WildSieve.MomentBounds
open Finset PartitionMoments
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The reciprocal binomial factor after i distinct hits have already been peeled. -/
def coefficient (i l : Nat) : ℚ :=
  (i.factorial : ℚ)*l.factorial/(i+l).factorial

@[simp] theorem coefficient_zero_left (l : Nat) : coefficient 0 l=1 := by
  simp [coefficient,Nat.factorial_ne_zero]
@[simp] theorem coefficient_zero_right (i : Nat) : coefficient i 0=1 := by
  simp [coefficient,Nat.factorial_ne_zero]

theorem coefficient_shift (i l : Nat) :
    coefficient i (l+1)*(i+1)=coefficient (i+1) l*(l+1) := by
  unfold coefficient
  rw [show i+(l+1)=i+1+l by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

noncomputable def series (H : Blocks V) (U : Finset V) (i k : Nat) : ℚ :=
  ∑ l∈range (k+1),(-1 : ℚ)^l*coefficient i l*(moment H U l : ℚ)

theorem series_step (H : Blocks V) (U : Finset V) (q i k : Nat) (size : U.card=3*q) :
    series H U i (k+1)=(ways q : ℚ) -
      (∑ T∈U.powersetCard 3∩H,series H (U\T) (i+1) k)/(i+1) := by
  classical
  let K := U.powersetCard 3∩H
  have term (l : Nat) :
      (-1 : ℚ)^(l+1)*coefficient i (l+1)*(moment H U (l+1) : ℚ) =
      -(∑ T∈K,(-1 : ℚ)^l*coefficient (i+1) l*(moment H (U\T) l : ℚ))/(i+1) := by
    rw [←mul_sum,←Nat.cast_sum]
    change _ = -(_ * (↑(∑ T∈U.powersetCard 3∩H,moment H (U\T) l) : ℚ))/(i+1)
    rw [←moment_step,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply (eq_div_iff (by positivity : (i : ℚ)+1≠0)).mpr
    rw [pow_succ]
    calc
      _ = -((-1 : ℚ)^l)*(coefficient i (l+1)*(i+1))*(moment H U (l+1) : ℚ) := by ring
      _ = _ := by rw [coefficient_shift]; ring
  unfold series
  rw [sum_range_succ']
  simp only [term,div_eq_mul_inv,←sum_mul,sum_neg_distrib,coefficient_zero_right,pow_zero,
    one_mul,moment_zero H U q size]
  rw [sum_comm (s:=range (k+1)) (t:=K)]
  ring

theorem series_initial (H : Blocks V) (U : Finset V) (k : Nat) :
    series H U 0 k=(partialMoment H U k : ℚ) := by
  simp [series,partialMoment]

noncomputable def average (H : Blocks V) (U : Finset V) (q i k : Nat) :=
  series H U i k/(ways q : ℚ)

theorem average_zero (H : Blocks V) (U : Finset V) (q i : Nat) (size : U.card=3*q) :
    average H U q i 0=1 := by
  simp [average,series, moment_zero H U q size,(ways_pos q).ne']

theorem average_step (H : Blocks V) (U : Finset V) (q i k : Nat) (size : U.card=3*(q+1)) :
    average H U (q+1) i (k+1)=1 -
      (∑ T∈U.powersetCard 3∩H,average H (U\T) q (i+1) k) /
        ((i+1 : ℚ)*(Nat.fast_choose (3*q+2) 2 : ℚ)) := by
  have d : (Nat.fast_choose (3*q+2) 2 : ℚ)≠0 := by
    rw [←Nat.choose_eq_fast_choose]
    exact_mod_cast (Nat.choose_pos (by omega : 2≤3*q+2)).ne'
  have w : (ways q : ℚ)≠0 := by exact_mod_cast (ways_pos q).ne'
  unfold average
  rw [series_step H U (q+1) i k size,ways,Nat.cast_mul]
  simp only [div_eq_mul_inv,←sum_mul]
  field_simp
  ring

theorem bounds_avoiding (H : Blocks V) (U : Finset V) (q k : Nat) :
    average H U q 0 (2*k+1)≤(avoiding H U : ℚ)/ways q ∧
      (avoiding H U : ℚ)/ways q≤average H U q 0 (2*k) := by
  obtain ⟨lo,hi⟩ := bonferroni H U k
  simp only [average,series_initial]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast lo) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg _)⟩

end WildSieve.MomentBounds
