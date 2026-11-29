import RootLabelRegions
import TripleIncidence

namespace WildSieve.RootLabelRegions
open Finset
variable {V C : Type} [LinearOrder V] [Fintype V] [Fintype C]

omit [Fintype V] in
/-- Given two vertices of a rooted triple, its remaining vertex is the
    missing mate of one of three points. The corresponding three colors
    each use an internal edge among the root and the prescribed pair. -/
theorem rooted_pair_degree (F : Factor V C) (r : V) (U : Finset V) (ru : r∉U) :
    TripleIncidence.PairBound (sides F {r} U 3) 3 := by
  classical
  intro P sp
  let K := TripleIncidence.throughPair (sides F {r} U 3) P
  by_cases ne : K.Nonempty
  · obtain ⟨T₀,h₀⟩ := ne
    obtain ⟨c₀,hc₀⟩ := side_mem.mp (mem_filter.mp h₀).1
    have pu := (mem_filter.mp h₀).2.trans (candidate_mem.mp hc₀).1
    have rp : r∉P := fun h => ru (pu h)
    let G := insert r P
    have gs : G.card=3 := by rw [card_insert_of_not_mem rp,sp]
    have rainbow : Rainbow F G := fun c => by
      have bound := ends_bound (F.invol c) G
      change (lowerEnds (F.f c) G).card≤1
      omega
    let cols := univ.filter fun c => 0<Inside F c G
    let lift (c : C) := (G ∪ G.image (F.f c)).erase r
    have subset : K⊆cols.image lift := by
      intro T ht
      obtain ⟨c,hc⟩ := side_mem.mp (mem_filter.mp ht).1
      obtain ⟨tu,sz,cl⟩ := candidate_mem.mp hc
      have pt : P⊆T := (mem_filter.mp ht).2
      have rt : r∉T := fun h => ru (tu h)
      have gin : G⊆insert r T := insert_subset_insert _ pt
      have close : Closed (F.f c) (insert r T) := by simpa using cl
      let D := G ∪ G.image (F.f c)
      have inc : D⊆insert r T := union_subset gin (by
        intro v hv
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
        exact close y (gin hy))
      have full : D=insert r T := by
        apply eq_of_subset_of_card_le inc
        have left : G⊆D := subset_union_left
        have proper : G≠D := by
          intro eq
          have closedG : Closed (F.f c) G := fun v hv => eq ▸ mem_union_right G (mem_image_of_mem _ hv)
          have parity := closed_size (F.invol c) (F.moving c) closedG
          omega
        have gt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨left,proper⟩)
        rw [card_insert_of_not_mem rt,sz]
        omega
      have inner : 0<Inside F c G := by
        change 0<(lowerEnds (F.f c) G).card
        have ex := external_size (F.invol c) (F.moving c) G
        have out : (forced (F.f c) G G).card≤1 := by
          have ss : forced (F.f c) G G ⊆ (insert r T)\G := by
            intro v hv
            exact mem_sdiff.mpr ⟨inc (mem_union_right _ (mem_sdiff.mp hv).1),(mem_sdiff.mp hv).2⟩
          exact (card_le_card ss).trans (by rw [card_sdiff gin,card_insert_of_not_mem rt,sz,gs])
        omega
      exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,inner⟩,by change D.erase r=T; rw [full,erase_insert rt]⟩
    exact (card_le_card subset).trans (card_image_le.trans (by rw [show cols.card=G.card.choose 2 from WildSieve.color_count F rainbow,gs]; decide))
  · change K.card≤3
    simp [not_nonempty_iff_eq_empty.mp ne]

end WildSieve.RootLabelRegions
