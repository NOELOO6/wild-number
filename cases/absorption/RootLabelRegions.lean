import MatchingSixes
import PlantedTriples
import Mathlib.Tactic.Linarith

namespace WildSieve.RootLabelRegions
open Finset
variable {V C : Type} [LinearOrder V] [Fintype V] [Fintype C]

noncomputable def labels (F : Factor V C) (r : V) (U : Finset V) :=
  ∑ c,(candidates F c {r} U 3).card

omit [Fintype V] [Fintype C] in
theorem label_count (F : Factor V C) (r : V) (U : Finset V) (ru : r∉U) (c : C) :
    (candidates F c {r} U 3).card=if F.f c r∈U then Inside F c U else 0 := by
  classical
  let y := F.f c r
  have mate {T : Finset V} (h : T∈candidates F c {r} U 3) : y∈T := by
    have cl := (candidate_mem.mp h).2.2
    have use := cl r (mem_union_left _ (mem_singleton_self _))
    exact (mem_union.mp use).resolve_left (fun ys => (F.moving c r) (mem_singleton.mp ys).symm)
  by_cases yu : y∈U
  · rw [if_pos yu]
    let E := candidates F c ∅ U 2
    have skip (S) (hs : S∈E) : y∉S := by
      obtain ⟨su,_,cl⟩ := candidate_mem.mp hs
      rw [empty_union] at cl
      exact fun ys => ru (su (by simpa [y,F.invol c r] using cl y ys))
    have eq : candidates F c {r} U 3=E.image (insert y) := by
      ext T
      constructor
      · intro h
        obtain ⟨tu,sz,cl⟩ := candidate_mem.mp h
        have yt := mate h
        refine mem_image.mpr ⟨T.erase y,candidate_mem.mpr ⟨(erase_subset _ _).trans tu,?_,?_⟩,insert_erase yt⟩
        · rw [card_erase_of_mem yt,sz]
        · rw [empty_union]
          intro v hv
          have vr : F.f c v≠r := fun eq => (mem_erase.mp hv).1 (by change v=F.f c r; rw [←eq,F.invol c])
          have vy : F.f c v≠y := fun eq => ru (tu (((F.invol c).injective eq) ▸ (mem_erase.mp hv).2))
          exact mem_erase.mpr ⟨vy,(mem_union.mp (cl v (mem_union_right _ (mem_erase.mp hv).2))).resolve_left
            (fun s => vr (mem_singleton.mp s))⟩
      · rintro h
        obtain ⟨S,hs,rfl⟩ := mem_image.mp h
        obtain ⟨su,sz,cl⟩ := candidate_mem.mp hs
        rw [empty_union] at cl
        refine candidate_mem.mpr ⟨insert_subset yu su,by rw [card_insert_of_not_mem (skip S hs),sz],?_⟩
        intro v hv
        rcases mem_union.mp hv with vr|vs
        · rw [mem_singleton.mp vr]
          exact mem_union_right _ (mem_insert_self _ _)
        rcases mem_insert.mp vs with eq|old
        · subst v
          exact mem_union_left _ (mem_singleton.mpr (F.invol c r))
        · exact mem_union_right _ (mem_insert_of_mem (cl v old))
    rw [eq,card_image_of_injOn]
    · exact (candidate_pairs F c U 1).trans (Nat.choose_one_right _)
    · intro S hs T ht eq
      simpa only [erase_insert (skip S hs),erase_insert (skip T ht)] using congrArg (fun P : Finset V => P.erase y) eq
  · rw [if_neg yu,card_eq_zero]
    exact eq_empty_iff_forall_not_mem.mpr fun T h => yu ((candidate_mem.mp h).1 (mate h))

omit [Fintype V] in
theorem label_formula (F : Factor V C) (r : V) (U : Finset V) (ru : r∉U) :
    labels F r U = ∑ c∈univ.filter (fun c => F.f c r∈U),Inside F c U := by
  classical
  unfold labels
  rw [sum_filter]
  exact sum_congr rfl (fun c _ => label_count F r U ru c)

omit [Fintype V] in
theorem color_count (F : Factor V C) (r : V) (U : Finset V) (ru : r∉U) :
    (univ.filter (fun c => F.f c r∈U)).card=U.card := by
  classical
  let A := univ.filter (fun c => F.f c r∈U)
  have eq : A.image (fun c => F.f c r)=U := by
    ext v
    constructor
    · rintro h
      obtain ⟨c,hc,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hc).2
    · intro h
      obtain ⟨c,hc⟩ := F.edge r v (fun eq => ru (eq ▸ h))
      exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hc ▸ h⟩,hc⟩
  exact (card_image_of_injective A (F.unique r)).symm.trans (congrArg Finset.card eq)

/-- Root labels in an ordinary region and its ordinary complement have a fixed
sum. Each color contributes the internal matching edges on its root mate's side. -/
theorem complement_count (F : Factor V C) (r : V) (U : Finset V) (ru : r∉U)
    (R : Finset V) (er : R=Uᶜ.erase r) :
    2*(labels F r U + labels F r R) + U.card*Fintype.card V =
      2*(U.card*U.card + R.card.choose 2) := by
  classical
  have rr : r∉R := er ▸ not_mem_erase _ _
  let A := univ.filter (fun c => F.f c r∈U)
  have ac : Aᶜ=univ.filter (fun c => F.f c r∈R) := by
    ext c
    simp [A,er,(F.moving c r).symm]
  have one (c : C) (hc : c∈A) :
      2*Inside F c U+Fintype.card V=2*Inside F c R+2*U.card := by
    have y := (mem_filter.mp hc).2
    have same : lowerEnds (F.f c) Uᶜ=lowerEnds (F.f c) R := by
      ext v
      change (_ ∈ _ ↔ _)
      rw [er]
      simp only [lowerEnds,mem_filter,mem_erase,mem_compl]
      constructor
      · rintro ⟨vu,lt,fu⟩
        refine ⟨⟨fun eq => fu (eq ▸ y),vu⟩,lt,fun eq => vu ?_,fu⟩
        simpa only [←eq,F.invol c v] using y
      · exact fun h => ⟨h.1.2,h.2.1,h.2.2.2⟩
    have balance := free_pair_size (F.invol c) (F.moving c) U
    rw [same,card_compl] at balance
    have d := ends_bound (F.invol c) U
    have images : U.image (F.f c)\U ⊆ Uᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    have extBound := card_le_card images
    change (forced (F.f c) U U).card≤Uᶜ.card at extBound
    rw [external_size (F.invol c) (F.moving c),card_compl] at extBound
    have cardU := U.card_le_univ
    unfold Inside
    omega
  have sum := sum_congr rfl one
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at sum
  have all := sum_add_sum_compl A (fun c => Inside F c R)
  rw [sum_inside] at all
  rw [label_formula F r U ru,label_formula F r R rr,←ac]
  change 2*((∑ c∈A,Inside F c U)+∑ c∈Aᶜ,Inside F c R)+_=_
  have num : A.card=U.card := color_count F r U ru
  rw [num] at sum
  nlinarith only [sum,all]

open Classical in
/-- The number of matching colors witnessing a particular rooted four-set. -/
noncomputable def copies (F : Factor V C) (r : V) (T : Finset V) : Nat :=
  (univ.filter (fun c => Closed (F.f c) (insert r T))).card

omit [Fintype V] in
theorem copies_range (F : Factor V C) (r : V) (U : Finset V) (ru : r∉U)
    (T : Finset V) (ht : T∈sides F {r} U 3) : 1≤copies F r T ∧ copies F r T≤3 := by
  classical
  obtain ⟨c,hc⟩ := side_mem.mp ht
  obtain ⟨tu,sz,cl⟩ := candidate_mem.mp hc
  have rt : r∉T := fun h => ru (tu h)
  refine ⟨card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,by simpa using cl⟩⟩,?_⟩
  apply le_trans _ (PlantedTriples.signature_counts F r T rt sz).1.le
  exact card_le_card (fun d hd => mem_filter.mpr ⟨mem_univ _,
    ((PlantedTriples.joint_iff F d r T rt sz).mp (mem_filter.mp hd).2).1⟩)

omit [Fintype V] in
theorem sum_copies (F : Factor V C) (r : V) (U : Finset V) :
    labels F r U=∑ T∈sides F {r} U 3,copies F r T := by
  classical
  let H := sides F {r} U 3
  have eq (c : C) : candidates F c {r} U 3=H.filter (fun T => Closed (F.f c) (insert r T)) := by
    ext T
    constructor
    · intro h
      exact mem_filter.mpr ⟨side_mem.mpr ⟨c,h⟩,by simpa using (candidate_mem.mp h).2.2⟩
    · intro h
      obtain ⟨c',hc⟩ := side_mem.mp (mem_filter.mp h).1
      exact candidate_mem.mpr ⟨(candidate_mem.mp hc).1,(candidate_mem.mp hc).2.1,by simpa using (mem_filter.mp h).2⟩
  simp only [labels,eq,copies,card_filter]
  rw [sum_comm]

omit [Fintype V] in
theorem distinct_loss (F : Factor V C) (r : V) (Q U : Finset V) (rq : r∉Q) (uq : U⊆Q) :
    let lost := (sides F {r} Q 3).card - (sides F {r} U 3).card
    labels F r U + lost ≤ labels F r Q ∧ labels F r Q ≤ labels F r U + 3*lost := by
  classical
  let A := sides F {r} Q 3
  let B := sides F {r} U 3
  have sub : B⊆A := by
    intro T ht
    obtain ⟨c,hc⟩ := side_mem.mp ht
    obtain ⟨tu,rest⟩ := candidate_mem.mp hc
    exact side_mem.mpr ⟨c,candidate_mem.mpr ⟨tu.trans uq,rest⟩⟩
  have bound (T) (h : T∈A\B) := copies_range F r Q rq T (mem_sdiff.mp h).1
  have lo := sum_le_sum (fun T h => (bound T h).1)
  have hi := sum_le_sum (fun T h => (bound T h).2)
  rw [sum_const,card_sdiff sub] at lo hi
  have eq := sum_sdiff sub (f:=copies F r)
  simp only [sum_copies]
  change (∑ T∈B,_) + (A.card-B.card) ≤ (∑ T∈A,_) ∧ (∑ T∈A,_)≤(∑ T∈B,_) + 3*(A.card-B.card)
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at lo hi
  rw [Nat.mul_comm] at hi
  omega

end WildSieve.RootLabelRegions
