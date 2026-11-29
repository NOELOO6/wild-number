import IntegerMoments

namespace WildSieve.MomentBounds
open Finset PartitionMoments TripleIncidence
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Ordered lists of disjoint hits on a region, before the remaining
    vertices are partitioned. -/
def chains (H : Blocks V) (U : Finset V) : Nat → Nat
  | 0 => 1
  | k+1 => ∑ T∈U.powersetCard 3∩H,chains H (U\T) k

theorem moment_chains (H : Blocks V) (U : Finset V) (q k : Nat) (sz : U.card=3*q) (depth : k≤q) :
    k.factorial*moment H U k=chains H U k*ways (q-k) := by
  induction k generalizing U q with
  | zero => simp [chains,moment_zero H U q sz]
  | succ k ih =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
    rw [Nat.factorial_succ,Nat.mul_comm (k+1),Nat.mul_assoc,moment_step,mul_sum,chains,sum_mul]
    apply sum_congr rfl
    intro T ht
    obtain ⟨sub,ts⟩ := mem_powersetCard.mp (mem_inter.mp ht).1
    simpa only [Nat.succ_sub_succ_eq_sub] using ih (U\T) q (by rw [card_sdiff sub,sz,ts]; omega) (by omega)

omit [Fintype V] in
theorem chains_step_cap (H : Blocks V) (U : Finset V) (k : Nat) :
    chains H U (k+1)≤chains H U k*H.card := by
  induction k generalizing U with
  | zero => simpa [chains] using card_le_card (show U.powersetCard 3∩H⊆H from inter_subset_right)
  | succ k ih =>
    change (∑ T∈U.powersetCard 3∩H,chains H (U\T) (k+1))≤(∑ T∈U.powersetCard 3∩H,chains H (U\T) k)*H.card
    rw [sum_mul]; exact sum_le_sum (fun T _ => ih (U\T))

omit [Fintype V] in
theorem chains_one (H : Blocks V) (U : Finset V) : chains H U 1=(U.powersetCard 3∩H).card := by simp [chains]

omit [Fintype V] in
theorem chains_two (K : Blocks V) (U : Finset V) (sub : K⊆U.powersetCard 3) : chains K U 2=pairCount K := by
  rw [chains,inter_eq_right.mpr sub]
  apply sum_congr rfl
  intro T _
  rw [chains_one]
  congr 1
  ext A
  simp only [mem_inter,mem_powersetCard,mem_filter]
  constructor
  · rintro ⟨⟨au,_⟩,ak⟩; exact ⟨ak,disjoint_left.mpr (fun v vt va => (mem_sdiff.mp (au va)).2 vt)⟩
  · rintro ⟨ak,d⟩
    have allowed := mem_powersetCard.mp (sub ak)
    exact ⟨⟨fun v hv => mem_sdiff.mpr ⟨allowed.1 hv,fun vt => disjoint_left.mp d vt hv⟩,allowed.2⟩,ak⟩

omit [Fintype V] in
/-- Pair degree three gives at most `3*(|U|-1)/2` selected triples at
    each vertex of U. A removed set can destroy at most this many per point. -/
theorem lost_triples (K : Blocks V) (U R : Finset V) (ku : K⊆U.powersetCard 3)
    (cap : PairBound K 3) : K.card≤(R.powersetCard 3∩K).card+(U\R).card*(3*(U.card-1)/2) := by
  classical
  let near (v : V) := K.filter (v∈·)
  have per (v : V) (vu : v∈U) : (near v).card≤3*(U.card-1)/2 := by
    let W := U.erase v
    have two (T) (ht : T∈near v) : (W.filter (·∈T)).card=2 := by
      have inc := mem_powersetCard.mp (ku (mem_filter.mp ht).1)
      have eq : W.filter (·∈T)=T.erase v := by
        ext x; simp only [W,mem_filter,mem_erase]; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,inc.1 h.2⟩,h.2⟩⟩
      rw [eq,card_erase_of_mem (mem_filter.mp ht).2,inc.2]
    have col (x) (hx : x∈W) : ((near v).filter (x∈·)).card≤3 := by
      apply le_trans _ (cap {x,v} (card_pair (mem_erase.mp hx).1))
      exact card_le_card (fun T h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,
        insert_subset (mem_filter.mp h).2 (singleton_subset_iff.mpr (mem_filter.mp (mem_filter.mp h).1).2)⟩)
    have eq : (∑ T∈near v,(W.filter (·∈T)).card)=∑ x∈W,((near v).filter (x∈·)).card := by
      simp only [card_filter]; rw [sum_comm]
    have b := sum_le_sum col
    rw [sum_congr rfl two,sum_const] at eq
    rw [sum_const,card_erase_of_mem vu] at b
    simp only [nsmul_eq_mul,Nat.cast_id] at b eq
    omega
  have cover : K⊆(R.powersetCard 3∩K)∪((U\R).biUnion near) := by
    intro T ht
    have base := mem_powersetCard.mp (ku ht)
    by_cases p : T⊆R
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_powersetCard.mpr ⟨p,base.2⟩,ht⟩)
    obtain ⟨v,vt,vr⟩ := not_subset.mp p
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨base.1 vt,vr⟩,mem_filter.mpr ⟨ht,vt⟩⟩)
  have cost := sum_le_sum (s:=U\R) (fun v h => per v (mem_sdiff.mp h).1)
  rw [sum_const,nsmul_eq_mul] at cost
  exact ((card_le_card cover).trans (card_union_le ..)).trans (Nat.add_le_add_left (card_biUnion_le.trans cost) _)

omit [Fintype V] in
theorem chains_three (K : Blocks V) (U : Finset V) (ku : K⊆U.powersetCard 3) (cap : PairBound K 3) :
    chains K U 2*(K.card-6*(3*(U.card-1)/2))≤chains K U 3 := by
  let L := K.card-6*(3*(U.card-1)/2)
  change (∑ T∈U.powersetCard 3∩K,chains K (U\T) 1)*L≤∑ T∈U.powersetCard 3∩K,chains K (U\T) 2
  rw [sum_mul]
  apply sum_le_sum
  intro T ht
  obtain ⟨tu,ts⟩ := mem_powersetCard.mp (mem_inter.mp ht).1
  rw [chains_one,chains]
  calc
    _ = ∑ S∈(U\T).powersetCard 3∩K,L := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro S hs
      obtain ⟨su,ss⟩ := mem_powersetCard.mp (mem_inter.mp hs).1
      let R := (U\T)\S
      have rs : R⊆U := sdiff_subset.trans sdiff_subset
      have count : (U\R).card=6 := by
        rw [card_sdiff rs,show R.card=(U\T).card-S.card from card_sdiff su,card_sdiff tu,ts,ss]
        have a := card_le_card su
        rw [card_sdiff tu,ts,ss] at a
        omega
      have lost := lost_triples K U R ku cap
      rw [count] at lost
      rw [chains_one]
      change K.card-6*(3*(U.card-1)/2)≤(R.powersetCard 3∩K).card
      omega

end WildSieve.MomentBounds
