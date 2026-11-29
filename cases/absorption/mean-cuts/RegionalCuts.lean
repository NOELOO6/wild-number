import FourthMoment

namespace WildSieve.MomentBounds
open Finset PartitionMoments TripleIncidence
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem chains_last (K : Blocks V) (q k u : Nat) (U : Finset V) (sz : U.card=3*q)
    (depth : k≤q) (cap : ∀ R : Finset V,R.card=3*(q-k) → (R.powersetCard 3∩K).card≤u) :
    chains K U (k+1)≤chains K U k*u := by
  induction k generalizing q U with
  | zero =>
    rw [chains_one]; simpa only [chains,Nat.one_mul] using cap U (by simpa using sz)
  | succ k ih =>
    change (∑ T∈U.powersetCard 3∩K,chains K (U\T) (k+1))≤(∑ T∈U.powersetCard 3∩K,chains K (U\T) k)*u
    rw [sum_mul]
    apply sum_le_sum
    intro T ht
    obtain ⟨sub,ts⟩ := mem_powersetCard.mp (mem_inter.mp ht).1
    exact ih (q-1) (U\T) (by rw [card_sdiff sub,sz,ts]; omega) (by omega)
      (fun R rs => cap R (by rwa [show q-(k+1)=q-1-k by omega]))

theorem regional_bound (H : Blocks V) (U : Finset V) (q a upper : Nat) (sz : U.card=3*q)
    (avail : a≤(U.powersetCard 3∩H).card) (pc : PairBound H 3)
    (region : ∀ R : Finset V,R.card=3*(q-3) → (R.powersetCard 3∩H).card≤upper) :
    24*avoiding H U≤regionalUpper q a (min a upper) := by
  by_cases tiny : q<4
  · simpa only [fourthUpper,regionalUpper,if_pos tiny] using fourth_upper H U q a sz avail pc
  apply regional_upper H U q a _ sz avail pc
  intro K sub ks
  rw [mul_min]
  apply le_min
  · simpa only [ks] using chains_step_cap K U 3
  · apply chains_last K q 3 upper U sz (by omega)
    intro R rs
    exact (card_le_card (fun T h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp (sub (mem_inter.mp h).2)).2⟩)).trans (region R rs)

end WildSieve.MomentBounds
