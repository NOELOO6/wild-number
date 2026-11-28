import Factors

namespace WildSieve.PlantedTriples
open Finset
variable {V C : Type} [LinearOrder V]

private theorem positive_inside (F : Factor V C) (c : C) (T : Finset V) :
    0 < Inside F c T ↔ ∃ v∈T, F.f c v∈T := by
  change 0 < (lowerEnds (F.f c) T).card ↔ _
  rw [card_pos]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2.2⟩
  · rintro ⟨v,hv,hw⟩
    rcases lt_or_gt_of_ne (F.moving c v) with h|h
    · exact ⟨v,mem_filter.mpr ⟨hv,h,hw⟩⟩
    · exact ⟨F.f c v,mem_filter.mpr ⟨hw,by rwa [F.invol c],by rwa [F.invol c]⟩⟩

/-- The two incidences in a one-triple signature jointly say that the
    root and that triple form a closed four-set. -/
theorem joint_iff (F : Factor V C) (c : C) (z : V) (T : Finset V)
    (outside : z∉T) (size : T.card=3) :
    Closed (F.f c) (insert z T) ↔ F.f c z∈T ∧ 0 < Inside F c T := by
  classical
  constructor
  · intro closed
    have mate : F.f c z ∈ T := (mem_insert.mp (closed z (mem_insert_self _ _))).resolve_left
      (F.moving c z).symm
    have sz : (T.erase (F.f c z)).card = 2 := by rw [card_erase_of_mem mate,size]
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (T.erase (F.f c z)).card by omega)
    have vt := (mem_erase.mp hv).2
    have ne : F.f c v ≠ z := fun h => (mem_erase.mp hv).1 (by rw [← h,F.invol c])
    exact ⟨mate,(positive_inside F c T).2 ⟨v,vt,
      (mem_insert.mp (closed v (mem_insert_of_mem vt))).resolve_left ne⟩⟩
  · rintro ⟨mate,inc⟩
    obtain ⟨v,hv,hw⟩ := (positive_inside F c T).1 inc
    have vn : v ≠ F.f c z := fun h => outside (by simpa only [h,F.invol c z] using hw)
    have wn : F.f c v ≠ F.f c z := fun h => outside ((F.invol c).injective h ▸ hv)
    have sub : ({v,F.f c v} : Finset V) ⊆ T.erase (F.f c z) := by
      intro a ha
      rcases (show a=v ∨ a=F.f c v by simpa only [mem_insert,mem_singleton] using ha) with rfl|rfl
      · exact mem_erase.mpr ⟨vn,hv⟩
      · exact mem_erase.mpr ⟨wn,hw⟩
    have eq : ({v,F.f c v} : Finset V) = T.erase (F.f c z) := by
      apply eq_of_subset_of_card_le sub
      rw [card_erase_of_mem mate,size,card_pair (F.moving c v)]
    intro a ha
    rcases mem_insert.mp ha with rfl|at'
    · exact mem_insert_of_mem mate
    by_cases am : a=F.f c z
    · rw [am,F.invol c]; exact mem_insert_self _ _
    have l := mem_erase.mpr ⟨am,at'⟩
    rw [← eq] at l
    rcases (show a=v ∨ a=F.f c v by simpa only [mem_insert,mem_singleton] using l) with rfl|rfl
    · exact mem_insert_of_mem hw
    · rw [F.invol c]; exact mem_insert_of_mem hv

/-- The root hits exactly three colors and an internal edge hits exactly
    three colors. Their intersection has the rooted label multiplicity. -/
theorem signature_counts [Fintype C] (F : Factor V C) (z : V) (T : Finset V)
    (outside : z∉T) (size : T.card=3) :
    (univ.filter (fun c => F.f c z∈T)).card=3 ∧
    (univ.filter (fun c => 0 < Inside F c T)).card=3 := by
  classical
  constructor
  · let cols := univ.filter (fun c => F.f c z∈T)
    have eq : cols.image (fun c => F.f c z) = T := by
      ext v
      constructor
      · intro h
        obtain ⟨c,hc,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hc).2
      · intro h
        obtain ⟨c,cv⟩ := F.edge z v (fun e => outside (e ▸ h))
        exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,cv ▸ h⟩,cv⟩
    have count := congrArg Finset.card eq
    rwa [card_image_of_injective _ (F.unique z),size] at count
  · have rainbow : Rainbow F T := by
      intro c
      have le := ends_bound (F.invol c) T
      change (lowerEnds (F.f c) T).card ≤ 1
      omega
    rw [color_count F rainbow,size]
    decide

#print axioms joint_iff
#print axioms signature_counts
end WildSieve.PlantedTriples
