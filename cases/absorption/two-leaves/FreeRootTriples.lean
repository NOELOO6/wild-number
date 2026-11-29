import LeafGraph
import RootRegionBounds
import RootPairDegree

namespace WildSieve.RootLabelRegions
open Finset
variable {V C : Type} [LinearOrder V] [Fintype V] [Fintype C]

theorem probe_iff (F : Factor V C) (B : Finset V) (r : V) (X : Finset (Free B)) :
    X∈ordinaryScopes F B r 1 ↔ X.card=3 ∧ ∃ c,Closed (F.f c) ({r} ∪ X.map (emb B)) := by
  constructor
  · intro h
    obtain ⟨D,allow,hc⟩ := (mem_gather _ _ _).mp h
    obtain ⟨sz,c,cl⟩ := pull_mem.mp hc
    refine ⟨sz,?_⟩
    rcases (show D=∅ ∨ D={r} by simpa [ordinaryD] using allow) with rfl|rfl
    · rw [empty_union] at cl
      have parity := closed_size (F.invol c) (F.moving c) cl
      rw [card_map,sz] at parity
      omega
    · exact ⟨c,cl⟩
  · rintro ⟨sz,c,cl⟩
    exact (mem_gather _ _ _).mpr ⟨{r},by simp [ordinaryD],pull_mem.mpr ⟨sz,c,cl⟩⟩

theorem mapped_probes (F : Factor V C) (B : Finset V) (r : V) (U : Finset (Free B)) :
    (U.powersetCard 3∩ordinaryScopes F B r 1).image (Finset.map (emb B)) = sides F {r} (U.map (emb B)) 3 := by
  classical
  ext T
  constructor
  · intro h
    obtain ⟨X,hx,rfl⟩ := mem_image.mp h
    obtain ⟨s,c,cl⟩ := (probe_iff F B r X).mp (mem_inter.mp hx).2
    exact side_mem.mpr ⟨c,candidate_mem.mpr ⟨map_subset_map.mpr (mem_powersetCard.mp (mem_inter.mp hx).1).1,
      by simpa using s,cl⟩⟩
  · intro h
    obtain ⟨c,hc⟩ := side_mem.mp h
    obtain ⟨tu,ts,cl⟩ := candidate_mem.mp hc
    rw [map_eq_image] at tu
    obtain ⟨X,xu,ex⟩ := subset_image_iff.mp tu
    rw [←map_eq_image] at ex
    subst T
    rw [card_map] at ts
    exact mem_image.mpr ⟨X,mem_inter.mpr ⟨mem_powersetCard.mpr ⟨xu,ts⟩,(probe_iff F B r X).mpr ⟨ts,c,cl⟩⟩,rfl⟩

theorem probe_count (F : Factor V C) (B : Finset V) (r : V) (U : Finset (Free B)) :
    (U.powersetCard 3∩ordinaryScopes F B r 1).card=(sides F {r} (U.map (emb B)) 3).card := by
  rw [←mapped_probes,card_image_of_injective _ (map_injective _)]

theorem probe_pair_degree (F : Factor V C) (B : Finset V) (r : V) (rb : r∈B) :
    TripleIncidence.PairBound (ordinaryScopes F B r 1) 3 := by
  classical
  intro P ps
  have cap := rooted_pair_degree F r Bᶜ (not_mem_compl.mpr rb) (P.map (emb B)) (by simpa using ps)
  apply le_trans _ cap
  apply card_le_card_of_injOn (Finset.map (emb B)) _ (map_injective _).injOn
  intro T ht
  obtain ⟨size,c,cl⟩ := (probe_iff F B r T).mp (mem_filter.mp ht).1
  exact mem_filter.mpr ⟨side_mem.mpr ⟨c,candidate_mem.mpr ⟨map_free _ _,by simpa using size,cl⟩⟩,
    map_subset_map.mpr (mem_filter.mp ht).2⟩

theorem free_region (F : Factor V C) (B : Finset V) (r : V) (rb : r∈B)
    (N : Nat) (sz : Fintype.card V=N) (even : 2*(N/2)=N) (U : Finset (Free B)) :
    let cap := regionCap N (labels F r Bᶜ) (sides F {r} Bᶜ 3).card U.card
    cap.1≤(U.powersetCard 3∩ordinaryScopes F B r 1).card ∧ (U.powersetCard 3∩ordinaryScopes F B r 1).card≤cap.2 := by
  rw [probe_count]
  simpa only [card_map] using regional_count F r Bᶜ (U.map (emb B)) (not_mem_compl.mpr rb) (map_free _ _) N sz even

end WildSieve.RootLabelRegions
