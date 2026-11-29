import TripleIncidence
import Mathlib.Tactic.Linarith

namespace WildSieve.TripleIncidence
open Finset
variable {V : Type} [DecidableEq V]

/-- Ordered pairs of disjoint triples in the same family. -/
def pairCount (H : Finset (Finset V)) := ∑ T∈H,(H.filter (Disjoint T)).card

private theorem exchange_card {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (R : Finset β) (p : α → β → Prop) [∀ a b,Decidable (p a b)] :
    (∑ a∈S,(R.filter (p a)).card)=∑ b∈R,(S.filter (fun a => p a b)).card := by
  simp only [card_filter]; rw [sum_comm]

theorem pair_count_upper (U : Finset V) (H : Finset (Finset V)) (sz : ∀ T∈H,T.card=3)
    (inside : ∀ T∈H,T⊆U) (bound : PairBound H 3) :
    U.card*pairCount H + 9*H.card^2 ≤ U.card*(H.card*(H.card+8)) := by
  classical
  let d (v : V) := (H.filter (v∈·)).card
  have row (T) (ht : T∈H) : (H.filter (Disjoint T)).card + (∑ v∈T,d v) + 1 ≤ H.card + 9 := by
    let G := T.powersetCard 2
    have point (A : Finset V) (ha : A∈H) :
        (if Disjoint T A then 1 else 0) + (T∩A).card + (if T=A then 1 else 0) =
        1+(G.filter (·⊆A)).card := by
      have pairs : G.filter (·⊆A)=(T∩A).powersetCard 2 := by
        ext P
        simp only [G,mem_filter,mem_powersetCard,subset_inter_iff]
        tauto
      rw [pairs,card_powersetCard]
      have d0 : Disjoint T A ↔ (T∩A).card=0 := by rw [card_eq_zero,disjoint_iff_inter_eq_empty]
      have d3 : T=A ↔ (T∩A).card=3 := by
        constructor
        · rintro rfl; simp [sz T ht]
        · intro card
          have eqT : T∩A=T := eq_of_subset_of_card_le inter_subset_left (by rw [card,sz T ht])
          have eqA : T∩A=A := eq_of_subset_of_card_le inter_subset_right (by rw [card,sz A ha])
          exact eqT.symm.trans eqA
      simp only [d0,d3]
      have ub := card_le_card (show T∩A⊆T from inter_subset_left)
      rw [sz T ht] at ub
      have cases : (T∩A).card=0 ∨ (T∩A).card=1 ∨ (T∩A).card=2 ∨ (T∩A).card=3 := by omega
      rcases cases with h|h|h|h <;> rw [h] <;> decide
    have cnt := sum_congr rfl point
    have numDis : (∑ A∈H,if Disjoint T A then 1 else 0)=(H.filter (Disjoint T)).card := (card_filter ..).symm
    have self : (∑ A∈H,if T=A then 1 else 0)=1 := by simp [ht]
    have overlaps : (∑ A∈H,(T∩A).card)=∑ v∈T,d v := by
      have e := exchange_card T H (fun v A => v∈A)
      simpa only [d,filter_mem_eq_inter] using e.symm
    have price (P) (hp : P∈G) : (H.filter (P⊆·)).card≤3 := bound P (mem_powersetCard.mp hp).2
    have cap := sum_le_sum price
    have switch := exchange_card H G (fun A P => P⊆A)
    rw [sum_const,card_powersetCard,sz T ht] at cap
    simp only [sum_add_distrib,numDis,self,overlaps,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,switch] at cnt
    norm_num at cap
    omega
  have b := sum_le_sum row
  have mass : (∑ v∈U,d v)=3*H.card := by
    have equal (T) (ht : T∈H) : (U.filter (·∈T)).card=3 := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (inside T ht),sz T ht]
    rw [show (∑ v∈U,d v)=_ from exchange_card U H (fun v T => v∈T),sum_congr rfl equal,sum_const]
    simp [Nat.mul_comm]
  have square : (∑ T∈H,∑ v∈T,d v)=∑ v∈U,(d v)^2 := by
    have col (v : V) : (∑ T∈H,if v∈T then d v else 0)=(d v)^2 := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,pow_two]
      rfl
    have per (T) (h : T∈H) : (∑ v∈T,d v)=∑ v∈U,if v∈T then d v else 0 := by
      rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (inside T h)]
    rw [sum_congr rfl per,sum_comm,sum_congr rfl (fun v _ => col v)]
  simp only [sum_add_distrib,square,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at b
  have cs := sum_le_sum (s:=U) (fun v _ => sum_le_sum (s:=U) (fun w _ => two_mul_le_add_sq (d v) (d w)))
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,←sum_mul,mass] at cs
  have scaled := Nat.mul_le_mul_left U.card (show pairCount H + (∑ v∈U,d v^2) ≤ H.card*(H.card+8) by unfold pairCount; nlinarith only [b])
  rw [Nat.mul_add] at scaled
  nlinarith only [scaled,cs]

theorem pair_arithmetic (a u P : Nat) (pos : 0<u) (count : u*P+9*a^2≤u*(a*(a+8))) :
    P≤a*(a+8)-(9*a^2+u-1)/u := by
  have room : P≤a*(a+8) := by
    exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans count) pos
  have gap : 9*a^2≤u*(a*(a+8)-P) := by
    rw [Nat.mul_sub_left_distrib]; omega
  have ceil : (9*a^2+u-1)/u≤a*(a+8)-P := by
    apply (Nat.div_le_iff_le_mul_add_pred pos).mpr
    rw [Nat.mul_comm]; omega
  omega

end WildSieve.TripleIncidence
