import OrderedMoments

namespace WildSieve.MomentBounds
open Finset PartitionMoments TripleIncidence
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem four_terms (K : Blocks V) (U : Finset V) (q : Nat) (sz : U.card=3*q)
    (depth : 4≤q) (ku : K⊆U.powersetCard 3) :
    24*avoiding K U+24*K.card*ways (q-1)+4*chains K U 3*ways (q-3) ≤
      24*ways q+12*pairCount K*ways (q-2)+chains K U 4*ways (q-4) := by
  have b := (bonferroni K U 2).2
  have h0 := moment_zero K U q sz
  have h1 := moment_chains K U q 1 sz (by omega)
  have h2 := moment_chains K U q 2 sz (by omega)
  have h3 := moment_chains K U q 3 sz (by omega)
  have h4 := moment_chains K U q 4 sz depth
  rw [chains_one,inter_eq_right.mpr ku] at h1
  rw [chains_two K U ku] at h2
  norm_num [partialMoment,sum_range_succ] at b
  norm_num [Nat.factorial] at h1 h2 h3 h4
  simp only [Nat.mul_assoc]
  omega

private theorem credit_bound (P T a L w z d : Nat) (pairs : P*L≤T) (saving : a*z≤4*w)
    (cap : d≤L*(4*w-a*z)) : P*d+T*(a*z)≤4*T*w := by
  have left := Nat.mul_le_mul_left P cap
  have right := Nat.mul_le_mul_right (4*w-a*z) pairs
  rw [Nat.mul_assoc] at right
  have add : (4*w-a*z)+a*z=4*w := Nat.sub_add_cancel saving
  have prod : T*((4*w-a*z)+a*z)=T*(4*w) := congrArg (T*·) add
  rw [Nat.mul_add] at prod
  have assoc : T*(4*w)=4*T*w := by ring
  omega

def regionalUpper (q a upper : Nat) :=
  if q<4 then 12*twiceUpper q a else
    let u := 3*q
    let P := a*(a+8)-(9*a^2+u-1)/u
    let L := a-6*(3*(u-1)/2)
    let credit := min (12*ways (q-2)) (L*(4*ways (q-3)-upper*ways (q-4)))
    min (24*ways q) ((24*ways q+P*(12*ways (q-2)-credit))-24*a*ways (q-1))

theorem regional_upper (H : Blocks V) (U : Finset V) (q a upper : Nat) (sz : U.card=3*q)
    (avail : a≤(U.powersetCard 3∩H).card) (cap : PairBound H 3)
    (residual : ∀ K⊆U.powersetCard 3∩H,K.card=a → chains K U 4≤chains K U 3*upper) :
    24*avoiding H U≤regionalUpper q a upper := by
  classical
  by_cases tiny : q<4
  · have e := Nat.mul_le_mul_left 12 (twice_upper H U q a sz avail cap)
    simpa [regionalUpper,tiny,←Nat.mul_assoc] using e
  let P := a*(a+8)-(9*a^2+3*q-1)/(3*q)
  let L := a-6*(3*(3*q-1)/2)
  let credit := min (12*ways (q-2)) (L*(4*ways (q-3)-upper*ways (q-4)))
  rw [regionalUpper,if_neg tiny]
  apply le_min
  · rw [avoiding_card]
    exact Nat.mul_le_mul_left 24 ((FilteredCuts.layouts H ∅ U).card_le_univ.trans_eq (card_layout q U sz))
  change 24*avoiding H U≤(24*ways q+P*(12*ways (q-2)-credit))-24*a*ways (q-1)
  by_cases profitable : upper*ways (q-4)≤4*ways (q-3)
  · obtain ⟨K,sub,ks⟩ := exists_subset_card_eq avail
    have ku := sub.trans inter_subset_left
    have kh := sub.trans inter_subset_right
    have capK : PairBound K 3 := fun S ss => (card_le_card (fun T h =>
      mem_filter.mpr ⟨kh (mem_filter.mp h).1,(mem_filter.mp h).2⟩)).trans (cap S ss)
    have pbound := pair_count_upper U K (fun T h => (mem_powersetCard.mp (ku h)).2)
      (fun T h => (mem_powersetCard.mp (ku h)).1) capK
    have p := pair_arithmetic K.card U.card (pairCount K) (by omega) pbound
    rw [ks,sz] at p
    have three := chains_three K U ku capK
    rw [chains_two K U ku,ks,sz] at three
    have fourth : chains K U 4*ways (q-4)≤chains K U 3*(upper*ways (q-4)) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (ways (q-4)) (residual K sub ks)
    have credit' := credit_bound (pairCount K) (chains K U 3) upper L (ways (q-3)) (ways (q-4)) credit
      three profitable (min_le_right ..)
    have raw := four_terms K U q sz (by omega) ku
    rw [ks] at raw
    have price : credit≤12*ways (q-2) := min_le_left ..
    have scaled := Nat.mul_le_mul_right (12*ways (q-2)-credit) (show pairCount K≤P from p)
    rw [Nat.mul_sub_left_distrib] at scaled
    have non := Nat.mul_le_mul_left (pairCount K) price
    have term : 12*pairCount K*ways (q-2)=pairCount K*(12*ways (q-2)) := by ring
    rw [term] at raw
    have correct := (Nat.add_le_add_left fourth (pairCount K*credit)).trans credit'
    have remove {x y loss base paid excess corr : Nat} (h : x+y+loss≤base+paid+excess)
        (c : corr+excess≤loss) (cp : corr≤paid) : x+y≤base+(paid-corr) := by omega
    have clean := remove raw correct non
    have budget := clean.trans (Nat.add_le_add_left scaled (24*ways q))
    have small := Nat.mul_le_mul_left 24 (avoiding_antitone kh U)
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_right small _).trans budget)
  · have zero : credit=0 := by simp [credit,Nat.sub_eq_zero_of_le (le_of_not_ge profitable)]
    rw [zero,Nat.sub_zero]
    have bound := Nat.mul_le_mul_left 12 (twice_upper H U q a sz avail cap)
    have qq : ¬q<2 := by omega
    rw [twiceUpper,if_neg qq] at bound
    change 12*(2*avoiding H U)≤12*((2*ways q+P*ways (q-2))-2*a*ways (q-1)) at bound
    rw [Nat.mul_sub_left_distrib,Nat.mul_add] at bound
    simpa only [←Nat.mul_assoc,Nat.mul_left_comm P 12] using bound

abbrev fourthUpper (q a : Nat) := regionalUpper q a a

theorem fourth_upper (H : Blocks V) (U : Finset V) (q a : Nat) (sz : U.card=3*q)
    (avail : a≤(U.powersetCard 3∩H).card) (cap : PairBound H 3) :
    24*avoiding H U≤fourthUpper q a := by
  apply regional_upper H U q a a sz avail cap
  intro K _ ks
  simpa only [ks] using chains_step_cap K U 3

end WildSieve.MomentBounds
