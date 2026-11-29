import OrderedMoments

namespace WildSieve.PairSample
open Finset TripleIncidence
variable {V : Type} [LinearOrder V]

def assemble (f : V → V) (R S : Finset V) := R ∪ (S ∪ S.image f)

def remaining (K : Finset (Finset V)) (X : Finset V) := K.filter (Disjoint X)

/-- A triple meeting none of the mandatory vertices can be excluded from
    the sampled side by avoiding at most three lower matching endpoints. -/
theorem surviving (f : V → V) (ff : Function.Involutive f) (K : Finset (Finset V))
    (size : ∀ T∈K,T.card=3) (R P : Finset V) (ordered : ∀ x∈P,x<f x) (b : Nat) :
    (remaining K R).card*(P.card-3).choose b ≤ ∑ S∈P.powersetCard b,(remaining K (assemble f R S)).card := by
  classical
  let rows := P.powersetCard b
  have one (T) (ht : T∈remaining K R) : (P.card-3).choose b≤(rows.filter (fun S => Disjoint (assemble f R S) T)).card := by
    let key (x : V) := min x (f x)
    let ban := T.image key
    have paid : ban.card≤3 := card_image_le.trans (size T (mem_filter.mp ht).1).le
    have left : P.card-3≤(P\ban).card := by
      have law := card_sdiff_add_card_inter P ban
      have cap := card_le_card (inter_subset_right : P∩ban⊆ban)
      omega
    apply (Nat.choose_le_choose b left).trans
    rw [←card_powersetCard]
    apply card_le_card
    intro S h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans sdiff_subset,sz⟩,disjoint_left.mpr ?_⟩
    intro v hv vt
    rcases mem_union.mp hv with vr|vp
    · exact disjoint_left.mp (mem_filter.mp ht).2 vr vt
    rcases mem_union.mp vp with vs|vs
    · obtain ⟨inP,no⟩ := mem_sdiff.mp (sub vs)
      apply no
      exact mem_image.mpr ⟨v,vt,min_eq_left (ordered v inP).le⟩
    · obtain ⟨x,xs,rfl⟩ := mem_image.mp vs
      obtain ⟨inP,no⟩ := mem_sdiff.mp (sub xs)
      apply no
      exact mem_image.mpr ⟨f x,vt,by simp only [key,ff x,min_eq_right (ordered x inP).le]⟩
  have collect := sum_le_sum one
  rw [sum_const,nsmul_eq_mul] at collect
  apply collect.trans
  simp only [remaining,card_filter] at *
  rw [sum_comm]
  apply sum_le_sum
  intro S _
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

/-- Every forbidden triple has three points in Q and at most three
    forbidden triples pass through a pair. -/
theorem eligible [Fintype V] (Q R : Finset V) (rq : R⊆Q) (K : Finset (Finset V))
    (ku : K⊆Q.powersetCard 3) (cap : PairBound K 3) :
    K.card-R.card*(3*(Q.card-1)/2)≤(remaining K R).card := by
  have lost := MomentBounds.lost_triples K Q (Q\R) ku cap
  rw [sdiff_sdiff_eq_self rq] at lost
  have eq : (Q\R).powersetCard 3∩K=remaining K R := by
    ext T
    simp only [mem_inter,mem_powersetCard,remaining,mem_filter]
    constructor
    · rintro ⟨⟨sub,_⟩,ht⟩; exact ⟨ht,disjoint_left.mpr (fun v vr vt => (mem_sdiff.mp (sub vt)).2 vr)⟩
    · rintro ⟨ht,dis⟩
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp (ku ht)
      exact ⟨⟨fun v hv => mem_sdiff.mpr ⟨sub hv,fun vr => disjoint_left.mp dis vr hv⟩,sz⟩,ht⟩
  rw [eq] at lost; omega

structure Price where
  top : Nat
  intercept : Nat
  slope : Nat
  denominator : Nat
  deriving DecidableEq,Repr

def rowPrice (p : Price) (pool b eligible : Nat) :=
  let count := Nat.fast_choose pool b
  min (count*p.top) ((count*p.intercept-p.slope*(eligible*Nat.fast_choose (pool-3) b))/p.denominator)

theorem sample_price (f : V → V) (ff : Function.Involutive f) (K : Finset (Finset V))
    (size : ∀ T∈K,T.card=3) (R P : Finset V) (ordered : ∀ x∈P,x<f x) (b g : Nat) (p : Price)
    (positive : 0<p.denominator) (en : g≤(remaining K R).card) (cost : Finset V → Nat)
    (budget : ∀ S∈P.powersetCard b,cost (assemble f R S)≤p.top ∧
      p.denominator*cost (assemble f R S)+p.slope*(remaining K (assemble f R S)).card≤p.intercept) :
    (∑ S∈P.powersetCard b,cost (assemble f R S))≤rowPrice p P.card b g := by
  have mx := sum_le_sum (fun S h => (budget S h).1)
  have slope := sum_le_sum (fun S h => (budget S h).2)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_powersetCard,nsmul_eq_mul,Nat.cast_id] at slope mx
  have hits := (Nat.mul_le_mul_right _ en).trans (surviving f ff K size R P ordered b)
  have discount := Nat.mul_le_mul_left p.slope hits
  simp only [rowPrice,←Nat.choose_eq_fast_choose,le_min_iff]
  refine ⟨mx,(Nat.le_div_iff_mul_le positive).mpr ?_⟩
  rw [Nat.mul_comm]
  omega

end WildSieve.PairSample
