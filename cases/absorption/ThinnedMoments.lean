import MomentBounds
import DisjointTriplePairs
import FilteredCuts

namespace WildSieve.MomentBounds
open Finset PartitionMoments TripleIncidence
variable {V : Type} [Fintype V] [DecidableEq V]

theorem avoiding_card (H : Blocks V) (U : Finset V) :
    avoiding H U=(FilteredCuts.layouts H ∅ U).card := by
  classical
  have ok (D : Layout U) : hits H D=0 ↔ ∀ T∈D.val,T∉H := by
    simp only [hits,card_eq_zero,disjoint_iff_inter_eq_empty.symm,disjoint_left]
  unfold avoiding population FilteredCuts.layouts
  rw [card_filter]
  apply sum_congr rfl
  intro D _
  simp [ok D]

theorem avoiding_antitone {H K : Blocks V} (sub : K⊆H) (U : Finset V) : avoiding H U≤avoiding K U := by
  rw [avoiding_card,avoiding_card]
  exact card_le_card (fun D h => FilteredCuts.mem_layouts.mpr (fun T ht =>
    ⟨fun member => (FilteredCuts.mem_layouts.mp h T ht).1 (sub member),(FilteredCuts.mem_layouts.mp h T ht).2⟩))

def choices (q : Nat) := Nat.fast_choose (3*q-1) 2

theorem two_moments (K : Blocks V) (U : Finset V) (q : Nat) (sz : U.card=3*(q+2))
    (sub : K⊆U.powersetCard 3) :
    average K U (q+2) 0 2=1-(K.card : ℚ)/choices (q+2)+
      (pairCount K : ℚ)/(2*(choices (q+2) : ℚ)*choices (q+1)) := by
  classical
  have subcell (T) (ht : T∈K) : (U\T).powersetCard 3∩K=K.filter (Disjoint T) := by
    ext A
    simp only [mem_inter,mem_powersetCard,mem_filter]
    constructor
    · rintro ⟨⟨inc,_⟩,ak⟩
      exact ⟨ak,disjoint_left.mpr (fun v vt va => (mem_sdiff.mp (inc va)).2 vt)⟩
    · rintro ⟨ak,dis⟩
      have a := mem_powersetCard.mp (sub ak)
      exact ⟨⟨fun v hv => mem_sdiff.mpr ⟨a.1 hv,fun vt => disjoint_left.mp dis vt hv⟩,a.2⟩,ak⟩
  have rec (T) (ht : T∈K) : average K (U\T) (q+1) 1 1=
      1-((K.filter (Disjoint T)).card : ℚ)/(2*choices (q+1)) := by
    obtain ⟨tu,ts⟩ := mem_powersetCard.mp (sub ht)
    have s : (U\T).card=3*(q+1) := by rw [card_sdiff tu,sz,ts]; omega
    rw [average_step K (U\T) q 1 0 s]
    have each (A) (ha : A∈(U\T).powersetCard 3∩K) : average K ((U\T)\A) q 2 0=1 := by
      obtain ⟨au,az⟩ := mem_powersetCard.mp (mem_inter.mp ha).1
      exact average_zero K _ q 2 (by rw [card_sdiff au,s,az]; omega)
    rw [sum_congr rfl each,sum_const,subcell T ht]
    norm_num [choices,show 3*(q+1)-1=3*q+2 by omega]
  have top := average_step K U (q+1) 0 1 sz
  rw [inter_eq_right.mpr sub,sum_congr rfl rec] at top
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,zero_add,one_mul,div_eq_mul_inv,
    ← sum_mul,← Nat.cast_sum,show ∑ T∈K,(K.filter (Disjoint T)).card=pairCount K from rfl] at top
  rw [top]
  simp only [choices,show 3*(q+2)-1=3*(q+1)+2 by omega,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Keep any `a` triples. The second Bonferroni bound for that subfamily
    gives an upper bound for avoidance of the entire family. -/
theorem thinned_upper (H : Blocks V) (U : Finset V) (q a : Nat) (sz : U.card=3*(q+2))
    (avail : a≤(U.powersetCard 3∩H).card) (cap : PairBound H 3) :
    (avoiding H U : ℚ)/ways (q+2)≤1-(a : ℚ)/choices (q+2)+
      ((a*(a+8)-(9*a^2+U.card-1)/U.card : Nat) : ℚ)/(2*(choices (q+2) : ℚ)*choices (q+1)) := by
  classical
  obtain ⟨K,sub,szK⟩ := exists_subset_card_eq avail
  have ku := sub.trans inter_subset_left
  have kh := sub.trans inter_subset_right
  have count := pair_count_upper U K (fun T ht => (mem_powersetCard.mp (ku ht)).2)
    (fun T ht => (mem_powersetCard.mp (ku ht)).1) (fun P szP => (card_le_card (fun T h =>
      mem_filter.mpr ⟨kh (mem_filter.mp h).1,(mem_filter.mp h).2⟩)).trans (cap P szP))
  rw [szK] at count
  have pos : 0<U.card := by omega
  have room : pairCount K≤a*(a+8) := by
    exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans count) pos
  have gap : 9*a^2≤U.card*(a*(a+8)-pairCount K) := by
    rw [Nat.mul_sub_left_distrib]; omega
  have ceil : (9*a^2+U.card-1)/U.card≤a*(a+8)-pairCount K := by
    apply (Nat.div_le_iff_le_mul_add_pred pos).mpr
    rw [Nat.mul_comm]; omega
  have P : pairCount K≤a*(a+8)-(9*a^2+U.card-1)/U.card := by omega
  have raw := (bounds_avoiding K U (q+2) 1).2
  rw [show 2*1=2 by decide,two_moments K U q sz ku,szK] at raw
  exact (div_le_div_of_nonneg_right (by exact_mod_cast avoiding_antitone kh U) (Nat.cast_nonneg _)).trans
    (raw.trans (add_le_add_left (div_le_div_of_nonneg_right (by exact_mod_cast P) (by positivity)) _))

end WildSieve.MomentBounds
