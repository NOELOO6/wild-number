import ThinnedMoments

namespace WildSieve.MomentBounds
open Finset PartitionMoments
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Clear the successive divisors `i+1,...,i+k` in the signed moment. -/
def scale (i : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (i+1)*scale (i+1) k

def integerBounds (cap : Nat → Nat × Nat) (i q : Nat) : Nat → Int × Int
  | 0 => (ways q,ways q)
  | k+1 =>
    let later := integerBounds cap (i+1) (q-1) k
    let base : Int := scale i (k+1)*ways q
    (base-max ((cap q).1*later.2) ((cap q).2*later.2),
     base-min ((cap q).1*later.1) ((cap q).2*later.1))

theorem integer_enclosure (H : Blocks V) (cap : Nat → Nat × Nat)
    (bound : ∀ q (U : Finset V),U.card=3*q →
      (cap q).1≤(U.powersetCard 3∩H).card ∧ (U.powersetCard 3∩H).card≤(cap q).2)
    (i q k : Nat) (U : Finset V) (size : U.card=3*q) (depth : k≤q) :
    ((integerBounds cap i q k).1 : ℚ)≤(scale i k : ℚ)*series H U i k ∧
      (scale i k : ℚ)*series H U i k≤((integerBounds cap i q k).2 : ℚ) := by
  classical
  induction k generalizing i q U with
  | zero => simp [integerBounds,scale,series,moment_zero H U q size]
  | succ k ih =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
    let K := U.powersetCard 3∩H
    let L := integerBounds cap (i+1) q k
    let y (T : Finset V) := (scale (i+1) k : ℚ)*series H (U\T) (i+1) k
    have row (T) (ht : T∈K) : (L.1 : ℚ)≤y T ∧ y T≤(L.2 : ℚ) := by
      obtain ⟨tu,ts⟩ := mem_powersetCard.mp (mem_inter.mp ht).1
      exact ih (i+1) q (U\T) (by rw [card_sdiff tu,size,ts]; omega) (by omega)
    have lo := sum_le_sum (fun T h => (row T h).1)
    have hi := sum_le_sum (fun T h => (row T h).2)
    simp only [sum_const,nsmul_eq_mul] at lo hi
    obtain ⟨a,b⟩ := bound _ _ size
    have ka : ((cap (q+1)).1 : ℚ)≤(K.card : ℚ) := by exact_mod_cast a
    have kb : (K.card : ℚ)≤((cap (q+1)).2 : ℚ) := by exact_mod_cast b
    have left : min ((cap (q+1)).1*(L.1 : ℚ)) ((cap (q+1)).2*(L.1 : ℚ))≤(K.card : ℚ)*L.1 := by
      by_cases pos : (0:ℚ)≤L.1
      · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_right ka pos)
      · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right kb (le_of_not_ge pos))
    have right : (K.card : ℚ)*L.2≤max ((cap (q+1)).1*(L.2 : ℚ)) ((cap (q+1)).2*(L.2 : ℚ)) := by
      by_cases pos : (0:ℚ)≤L.2
      · exact (mul_le_mul_of_nonneg_right kb pos).trans (le_max_right ..)
      · exact (mul_le_mul_of_nonpos_right ka (le_of_not_ge pos)).trans (le_max_left ..)
    have step : (scale i (k+1) : ℚ)*series H U i (k+1)=
        (scale i (k+1) : ℚ)*ways (q+1)-∑ T∈K,y T := by
      rw [series_step H U (q+1) i k size]
      simp only [y,←mul_sum,scale,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      change (_ : ℚ)*(_-((∑ T∈K,_)/_))=_
      field_simp; ring
    rw [step]
    simp only [integerBounds,Nat.add_sub_cancel,Int.cast_sub,Int.cast_min,Int.cast_max,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    exact ⟨sub_le_sub_left (hi.trans right) _,sub_le_sub_left (left.trans lo) _⟩

theorem five_lower (H : Blocks V) (cap : Nat → Nat × Nat)
    (bound : ∀ q (U : Finset V),U.card=3*q → (cap q).1≤(U.powersetCard 3∩H).card ∧ (U.powersetCard 3∩H).card≤(cap q).2)
    (t : Nat) (U : Finset V) (size : U.card=3*t) (depth : 5≤t) :
    (integerBounds cap 0 t 5).1≤120*(avoiding H U : Int) := by
  have l := (integer_enclosure H cap bound 0 t 5 U size depth).1
  rw [series_initial,show scale 0 5=120 by decide] at l
  have b := (bonferroni H U 2).1
  have e : (integerBounds cap 0 t 5).1≤120*partialMoment H U 5 := by exact_mod_cast l
  exact e.trans (Int.mul_le_mul_of_nonneg_left b (by decide))

/-- Twice the upper number of clean layouts. It uses the number of ordered
    disjoint pairs in a thinned family, scaled to the number of completions. -/
def twiceUpper (q a : Nat) :=
  if q<2 then 2*ways q else
    let P := a*(a+8)-(9*a^2+3*q-1)/(3*q)
    (2*ways q+P*ways (q-2)) - 2*a*ways (q-1)

theorem twice_upper (H : Blocks V) (U : Finset V) (q a : Nat) (sz : U.card=3*q)
    (avail : a≤(U.powersetCard 3∩H).card) (cap : TripleIncidence.PairBound H 3) :
    2*avoiding H U≤twiceUpper q a := by
  by_cases tiny : q<2
  · rw [twiceUpper,if_pos tiny,avoiding_card]
    exact Nat.mul_le_mul_left 2 ((FilteredCuts.layouts H ∅ U).card_le_univ.trans_eq (card_layout q U sz))
  · obtain ⟨j,rfl⟩ : ∃ j,q=j+2 := ⟨q-2,by omega⟩
    let P := a*(a+8)-(9*a^2+3*(j+2)-1)/(3*(j+2))
    have upper := thinned_upper H U j a sz avail cap
    rw [sz] at upper
    change (avoiding H U : ℚ)/ways (j+2) ≤ 1-(a : ℚ)/choices (j+2)+(P : ℚ)/(2*choices (j+2)*choices (j+1)) at upper
    have step (k : Nat) : ways (k+1)=choices (k+1)*ways k := by
      simp [choices,ways,show 3*(k+1)-1=3*k+2 by omega]
    have pos (k : Nat) : (0:ℚ)<choices (k+1) := by
      have w := ways_pos (k+1)
      rw [step] at w
      exact_mod_cast Nat.pos_of_mul_pos_right w
    have w : (0:ℚ)<ways j := by exact_mod_cast ways_pos j
    have up := (div_le_iff₀ (show (0:ℚ)<ways (j+2) by exact_mod_cast ways_pos (j+2))).mp upper
    rw [step (j+1),step j,Nat.cast_mul,Nat.cast_mul] at up
    have c1 := pos j
    have c2 : (0:ℚ)<choices (j+2) := pos (j+1)
    have alg : 2*((1-(a : ℚ)/choices (j+2)+(P : ℚ)/(2*choices (j+2)*choices (j+1)))*
        (choices (j+2)*(choices (j+1)*(ways j : ℚ)))) =
        2*(choices (j+2)*(choices (j+1)*(ways j : ℚ)))-2*a*(choices (j+1)*ways j)+P*ways j := by
      field_simp [c1.ne',c2.ne']; ring
    have full : 2*avoiding H U + 2*a*ways (j+1)≤2*ways (j+2)+P*ways j := by
      rw [step (j+1),step j]
      exact_mod_cast (show 2*(avoiding H U : ℚ)+2*a*(choices (j+1)*ways j)≤
        2*(choices (j+2)*(choices (j+1)*(ways j : ℚ)))+P*ways j by linarith only [alg,up])
    simp only [twiceUpper,if_neg tiny,Nat.add_sub_cancel]
    change 2*avoiding H U≤2*ways (j+2)+P*ways j-2*a*ways (j+1)
    omega

end WildSieve.MomentBounds
