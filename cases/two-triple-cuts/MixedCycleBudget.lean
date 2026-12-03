import SparseCyclePairs
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WildNumber.MixedCycleBudget
open Finset

abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat

def rows : List Row :=
  ((include_str "forest/mixed-cycle-margins.txt").splitOn "\n").filterMap fun line =>
    match (line.splitOn " ").map String.toNat? with
    | [some a,some b,some p,some d,some e,some s] => some (a,b,p,d,e,s)
    | _ => none

def intervalCheck : Nat → List Row → Bool
  | lo, [] => lo == 119801
  | lo, (a,b,p,d,e,s)::rest =>
    a == lo && a ≤ b &&
      1275*(d+s) + 250*e + 21608019639325 ≤ 1275*150*p && intervalCheck (b+1) rest

theorem checked : rows.length = 133 ∧ intervalCheck 58650 rows = true := by native_decide

/-- Discarding repeated labels costs at most the number of unordered pairs
of labels on each six-set. At most five colors can be closed on six points. -/
theorem repeated_six (n : Nat) (h : n ≤ 5) : n-1 ≤ n.choose 2 := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The general forest bounds imply the X-range covered by the table. -/
theorem loss_range (d f : Nat) (hd : d ≤ 250) (lower : 117300 ≤ 2*f+9*d)
    (upper : f ≤ 117300) : 58650 ≤ 10*d+f ∧ 10*d+f ≤ 119800 := by omega

theorem mixed_price {ι : Type*} (pairs : Finset ι) (count : pairs.card=1275)
    (cost defects : ι → ℚ) (base slope single mass : ℚ) (nonneg : 0 ≤ slope)
    (individual : ∀ i ∈ pairs, cost i ≤ base + defects i * slope)
    (total : ∑ i ∈ pairs, defects i ≤ 250)
    (budget : 1275*(base+single) + 250*slope < 1275*150*mass) :
    (∑ i ∈ pairs, cost i) + 1275*single < 1275*150*mass := by
  have h := Finset.sum_le_sum individual
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,count,← Finset.sum_mul] at h
  have small := mul_le_mul_of_nonneg_right total nonneg
  norm_num at h
  linarith


/-- Among the vertices that avoid every square, select one hitting sufficiently
many six-cycles. Each cycle is counted separately for its pair of colors. -/
theorem choose_root {ι : Type*} (roots : Finset ι) (touches : ι → Nat)
    (q four : Nat) (leTotal : ∀ r ∈ roots, touches r ≤ q)
    (gain : roots.card*(q+four) < roots.card*251 + ∑ r ∈ roots, touches r) :
    ∃ r ∈ roots, four + (q-touches r) ≤ 250 := by
  by_contra none
  have low (r) (hr : r ∈ roots) : 251 + touches r ≤ q + four := by
    have h : ¬ four + (q-touches r) ≤ 250 := fun h => none ⟨r,hr,h⟩
    have := leTotal r hr
    omega
  have h := Finset.sum_le_sum low
  simp [Finset.sum_add_distrib] at h
  exact (not_lt_of_ge h) gain

/-- With no squares, every six-cycle has all six vertices available as roots. -/
theorem root_for_283 (touches : Fin 52 → Nat) (q : Nat) (hq : q ≤ 283)
    (leTotal : ∀ r, touches r ≤ q) (incidences : ∑ r, touches r = 6*q) :
    ∃ r, q-touches r ≤ 250 := by
  obtain ⟨r,_,bound⟩ := choose_root Finset.univ touches q 0
    (fun r _ => leTotal r) (by simp [incidences]; omega)
  exact ⟨r,by simpa using bound⟩

/-- For one square, at least two vertices of every six-cycle remain available. -/
theorem root_for_260 {ι : Type*} (outside : Finset ι) (size : outside.card = 48)
    (touches : ι → Nat) (q : Nat) (hq : q ≤ 260) (leTotal : ∀ r ∈ outside, touches r ≤ q)
    (incidences : 2*q ≤ ∑ r ∈ outside, touches r) :
    ∃ r ∈ outside, 1+(q-touches r) ≤ 250 :=
  choose_root outside touches q 1 leTotal (by rw [size]; omega)

end WildNumber.MixedCycleBudget
