import SixSetSpoilage
import RootedPairLabels

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
namespace WildNumber.RootTripleCofaces
open Finset WildNumber.ManySquares WildNumber.SquareColorings WildExact
noncomputable section

/-- Matching edges meeting a prescribed set of vertices. -/
def required (g : G) (c : C) (s : Finset V) : Sets := s.image (edge g c)

def available (g : G) (c : C) (r : V) := (edges g c).erase (edge g c r)

def cofaces (g : G) (c : C) (r : V) (t : Finset V) : Sets :=
  ((univ : Finset V).powersetCard 6).filter (fun s => r ∉ s ∧ c ∈ closingColors g s ∧ t ⊆ s)

private theorem req_sub (g : G) (c : C) (s : Finset V) : required g c s ⊆ edges g c := by
  rintro e he
  obtain ⟨v,_,rfl⟩ := mem_image.mp he
  exact edges_mem g c v

private theorem union_card (g : G) (c : C) {a : Sets} (h : a ⊆ edges g c) :
    (a.biUnion id).card=2*a.card := by
  have dis : a.toSet.PairwiseDisjoint id := fun e he f hf ne => exclusive g c (h he) (h hf) ne
  rw [card_biUnion dis]
  calc ∑ e ∈ a, e.card = ∑ _ ∈ a, (2:Nat) := sum_congr rfl (fun e he => all_edge_sizes g c (h he))
       _ = _ := by simp [Nat.mul_comm]

private theorem recover (g : G) (c : C) {a : Sets} (h : a ⊆ edges g c) :
    required g c (a.biUnion id)=a := by
  ext e
  constructor
  · intro he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,hv⟩ := mem_biUnion.mp hv
    exact owner g c (h hb) hv ▸ hb
  · intro he
    obtain ⟨v,_,hv⟩ := mem_image.mp (h he)
    refine mem_image.mpr ⟨v,mem_biUnion.mpr ⟨e,he,?_⟩,hv⟩
    rw [← hv]; exact in_edge g c v

private theorem recover_closed (g : G) (c : C) {s : Finset V} (h : c ∈ closingColors g s) :
    (required g c s).biUnion id = s := by
  have closed : ∀ x ∈ s, mate g c x ∈ s := (mem_filter.mp h).2
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact (insert_subset hv (singleton_subset_iff.mpr (closed v hv)) : edge g c v ⊆ s) hx
  · intro hx
    exact mem_biUnion.mpr ⟨edge g c x,mem_image_of_mem _ hx,in_edge g c x⟩

private theorem count_extensions {α : Type*} [DecidableEq α] (a k : Finset α) (t : Nat)
    (hk : k⊆a) (ht : k.card≤t) :
    ((a.powersetCard t).filter (fun b => k⊆b)).card=(a.card-k.card).choose (t-k.card) := by
  classical
  let extra := (a \ k).powersetCard (t-k.card)
  have eq : ((a.powersetCard t).filter (fun b => k⊆b)) = extra.image (fun b => k ∪ b) := by
    ext b
    constructor
    · intro hb
      obtain ⟨hb,hkb⟩ := mem_filter.mp hb
      obtain ⟨hba,size⟩ := mem_powersetCard.mp hb
      refine mem_image.mpr ⟨b \ k,mem_powersetCard.mpr ⟨(fun _ h => mem_sdiff.mpr ⟨hba (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩),?_⟩,?_⟩
      · rw [card_sdiff hkb,size]
      · exact union_sdiff_of_subset hkb
    · intro hb
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      obtain ⟨sub,size⟩ := mem_powersetCard.mp hv
      have dis : Disjoint k v := disjoint_left.mpr (fun _ hx hv => (mem_sdiff.mp (sub hv)).2 hx)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hk (sub.trans sdiff_subset),?_⟩,subset_union_left⟩
      rw [card_union_of_disjoint dis,size]; omega
  rw [eq,card_image_of_injOn]
  · simp [extra,card_sdiff hk]
  · intro b hb c hc eq
    have dis (v) (hv : v ∈ extra) : Disjoint v k := disjoint_left.mpr
      (fun _ h1 h2 => (mem_sdiff.mp ((mem_powersetCard.mp hv).1 h1)).2 h2)
    have rem := congrArg (fun z => z \ k) eq
    simpa [union_sdiff_distrib,sdiff_eq_self_of_disjoint (dis b hb),sdiff_eq_self_of_disjoint (dis c hc)] using rem

/-- Count all ordinary matching-closed six-sets through the prescribed
vertices. Required matching edges may include the edge at the removed root. -/
theorem coface_count (g : G) (c : C) (r : V) (t : Finset V) (ht : t.card=3) :
    let k := required g c t
    (cofaces g c r t).card = if k ⊆ available g c r then (25-k.card).choose (3-k.card) else 0 := by
  classical
  let A := available g c r
  let K := required g c t
  let choices := (A.powersetCard 3).filter (fun b => K ⊆ b)
  have aSub : A ⊆ edges g c := erase_subset _ _
  have small : K.card ≤ 3 := ht ▸ (card_image_le : (t.image (edge g c)).card ≤ t.card)
  have eq : cofaces g c r t = choices.image (fun b => b.biUnion id) := by
    ext s
    constructor
    · intro h
      obtain ⟨hs,hr,closed,sub⟩ := mem_filter.mp h
      have back := recover_closed g c closed
      have eligible : required g c s ⊆ A := by
        intro e he
        refine mem_erase.mpr ⟨?_,req_sub g c s he⟩
        rintro rfl
        exact hr (back ▸ mem_biUnion.mpr ⟨edge g c r,he,in_edge g c r⟩)
      have size := union_card g c (req_sub g c s)
      rw [back,(mem_powersetCard.mp hs).2] at size
      exact mem_image.mpr ⟨required g c s,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨eligible,by omega⟩,
        image_subset_image sub⟩,back⟩
    · intro hs
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
      obtain ⟨hb,req⟩ := mem_filter.mp hb
      obtain ⟨sub,size⟩ := mem_powersetCard.mp hb
      have edgeSub := sub.trans aSub
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [union_card g c edgeSub,size]⟩,?_,?_,?_⟩
      · intro hr
        obtain ⟨e,he,mem⟩ := mem_biUnion.mp hr
        exact (mem_erase.mp (sub he)).1 (owner g c (edgeSub he) mem).symm
      · refine mem_filter.mpr ⟨mem_univ _,?_⟩
        intro v hv
        obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
        refine mem_biUnion.mpr ⟨e,he,?_⟩
        rw [← owner g c (edgeSub he) hv]; simp [edge]
      · intro v hv
        exact mem_biUnion.mpr ⟨edge g c v,req (mem_image_of_mem _ hv),in_edge g c v⟩
  rw [eq,card_image_of_injOn]
  · change choices.card = if K ⊆ A then _ else _
    split_ifs with h
    · have countA : A.card=25 := by simp [A,available,card_erase_of_mem (edges_mem g c r),edge_count]
      rw [count_extensions A K 3 h small,countA]
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_not_mem.mpr
      intro b hb
      obtain ⟨h1,h2⟩ := mem_filter.mp hb
      exact h (h2.trans (mem_powersetCard.mp h1).1)
  · intro a ha b hb same
    have sub (v) (hv : v∈choices) := ((mem_powersetCard.mp (mem_filter.mp hv).1).1).trans aSub
    simpa only [recover g c (sub a ha),recover g c (sub b hb)] using congrArg (required g c) same

private theorem vertex_covered (g : G) (c : C) (t : Finset V) : t⊆(required g c t).biUnion id :=
  fun x hx => mem_biUnion.mpr ⟨edge g c x,mem_image_of_mem _ hx,in_edge g c x⟩

private theorem four_closed (g : G) (c : C) (s : Finset V) (hs : s∈colorFours g c) :
    c∈closingColors g s := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro x hx
  obtain ⟨e,_,eq⟩ := mem_image.mp ((through_iff g c x).mpr ⟨hs,hx⟩)
  rw [← eq]; exact mem_union_left _ (by simp [edge])

private theorem union_two (g : G) (c : C) {u : Sets} (sub : u⊆edges g c) (size : u.card=2) :
    u.biUnion id ∈ colorFours g c := by
  obtain ⟨e,f,ne,rfl⟩ := card_eq_two.mp size
  have ef : e∈edges g c := sub (by simp)
  have ff : f∈edges g c := sub (by simp)
  obtain ⟨x,_,eq⟩ := mem_image.mp ef
  simp only [biUnion_insert,singleton_biUnion,id_eq]
  apply mem_biUnion.mpr
  refine ⟨x,mem_univ _,mem_image.mpr ⟨f,mem_erase.mpr ⟨?_,ff⟩,?_⟩⟩
  · rw [eq]; exact ne.symm
  · rw [eq]

private theorem required_size (g : G) (c : C) {x y z : V} (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (required g c {x,y,z}).card = if c∈({g.paint x y,g.paint x z,g.paint y z} : Finset C) then 2 else 3 := by
  classical
  let t : Finset V := {x,y,z}
  have three : t.card=3 := by simp [t,xy,xz,yz]
  have lower := card_le_card (vertex_covered g c t)
  rw [union_card g c (req_sub g c t),three] at lower
  have upper : (required g c t).card≤3 := three ▸ (card_image_le : (t.image (edge g c)).card≤t.card)
  have tri := triangle_completions g c xy xz yz
  change (required g c t).card = _
  split_ifs with hc
  · rw [if_pos hc] at tri
    obtain ⟨s,hs⟩ := card_pos.mp (show 0<(throughThree g c x y z).card by omega)
    obtain ⟨hs,hx,hy,hz⟩ := mem_filter.mp hs
    have sub : t⊆s := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    have reqSize := union_card g c (req_sub g c s)
    rw [recover_closed g c (four_closed g c s hs),four g s (mem_biUnion.mpr ⟨c,mem_univ _,hs⟩)] at reqSize
    have le := card_le_card (image_subset_image (f:=edge g c) sub)
    change (required g c t).card≤(required g c s).card at le
    omega
  · rw [if_neg hc] at tri
    by_contra bad
    have size : (required g c t).card=2 := by
      change (required g c t).card ≠ 3 at bad
      omega
    let s := (required g c t).biUnion id
    have closed := union_two g c (req_sub g c t) size
    have cover := vertex_covered g c t
    have mem : s ∈ throughThree g c x y z := mem_filter.mpr ⟨closed,cover (by simp [t]),cover (by simp [t]),cover (by simp [t])⟩
    have := card_pos.mpr ⟨s,mem⟩
    omega

private theorem needed_ordinary (g : G) (c : C) (r : V) (t : Finset V) (hr : r∉t) :
    required g c t⊆available g c r ↔ c∉t.image (g.paint r) := by
  classical
  have same {x : V} (hx : x ∈ t) : edge g c x = edge g c r ↔ g.paint r x=c := by
    have ne : r≠x := fun h => hr (h ▸ hx)
    constructor
    · intro h
      have mem : x∈edge g c r := h ▸ in_edge g c x
      have eq : x=mate g c r := (mem_insert.mp mem).resolve_left (Ne.symm ne) |> mem_singleton.mp
      rw [eq];exact (mate_spec g c r).2
    · intro h
      have eq := g.proper r x (mate g c r) ne (mate_spec g c r).1 (h.trans (mate_spec g c r).2.symm)
      exact edge_eq_of_mem g c (eq ▸ (by simp [edge]) : x∈edge g c r)
  constructor
  · intro sub hc
    obtain ⟨x,hx,eq⟩ := mem_image.mp hc
    exact (mem_erase.mp (sub (mem_image_of_mem _ hx))).1 ((same hx).mpr eq)
  · intro hc e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact mem_erase.mpr ⟨fun h => hc (mem_image.mpr ⟨x,hx,(same hx).mp h⟩), edges_mem g c x⟩

/-- A rooted triple with f labels is contained in 114−22f ordinary
six-sets counted with matching-color multiplicity. The formula also
covers an unmarked three-set, where f is zero. -/
theorem through_one (g : G) (r : V) (t : Finset V) (ordinary : r∉t) (three : t.card=3) :
    (∑ c : C, (cofaces g c r t).card) + 22*labels g (insert r t) = 114 := by
  classical
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp three
  let t : Finset V := {x,y,z}
  let star := t.image (g.paint r)
  let tri : Finset C := {g.paint x y,g.paint x z,g.paint y z}
  have starCard : star.card = 3 := by
    change (t.image _).card = 3
    rw [card_image_of_injOn]; exact three
    intro a ha b hb eq
    exact g.proper r a b (fun h => ordinary (h ▸ ha)) (fun h => ordinary (h ▸ hb)) eq
  have triCard : tri.card=3 := by
    have a : g.paint x y ≠ g.paint x z := fun h => yz (g.proper _ _ _ xy xz h)
    have b : g.paint x y ≠ g.paint y z := fun h => xz (g.proper _ _ _ xy.symm yz ((g.symm y x).trans h))
    have d : g.paint x z ≠ g.paint y z := fun h => xy (g.proper _ _ _ xz.symm yz.symm ((g.symm z x).trans (h.trans (g.symm y z))))
    simp [tri,a,b,d]
  have both : colors g (insert r t) = star ∩ tri := by
    ext c
    have count := triangle_completions g c xy xz yz
    change (throughThree g c x y z).card = if c∈tri then 1 else 0 at count
    constructor
    · intro hc
      have inside := (mem_filter.mp hc).2
      have closed := (mem_filter.mp (four_closed g c (insert r t) inside)).2
      have ret : mate g c r ∈ t := (mem_insert.mp (closed r (mem_insert_self _ _))).resolve_left (mate_spec g c r).1.symm
      have face : insert r t ∈ throughThree g c x y z := mem_filter.mpr
        ⟨inside,mem_insert_of_mem (by simp [t]),mem_insert_of_mem (by simp [t]),mem_insert_of_mem (by simp [t])⟩
      refine mem_inter.mpr ⟨mem_image.mpr ⟨_,ret,(mate_spec g c r).2⟩,?_⟩
      by_contra h
      rw [if_neg h] at count
      exact (Nat.ne_of_gt (card_pos.mpr ⟨_,face⟩)) count
    · intro hc
      obtain ⟨hs,ht⟩ := mem_inter.mp hc
      rw [if_pos ht] at count
      obtain ⟨s,hsf⟩ := card_pos.mp (show 0<(throughThree g c x y z).card by omega)
      obtain ⟨hcf,hx,hy,hz⟩ := mem_filter.mp hsf
      have sub : t⊆s := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
      obtain ⟨v,hv,edgeColor⟩ := mem_image.mp hs
      have rv : r≠v := fun h => ordinary (h ▸ hv)
      have partner := g.proper r v (mate g c r) rv (mate_spec g c r).1 (edgeColor.trans (mate_spec g c r).2.symm)
      have root_in := (mem_filter.mp (four_closed g c s hcf)).2 v (sub hv)
      rw [partner,mate_involutive] at root_in
      have scard := four g s (mem_biUnion.mpr ⟨c,mem_univ _,hcf⟩)
      have eq : insert r t = s := eq_of_subset_of_card_le (insert_subset root_in sub)
        (by rw [card_insert_of_not_mem ordinary,scard];change 4≤t.card+1; have sz : t.card=3 := three; omega)
      exact mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hcf⟩
  have term (c : C) : (cofaces g c r t).card + (if c∈star then 1 else 0) +
      22*(if c∈star ∩ tri then 1 else 0) = 1+22*(if c∈tri then 1 else 0) := by
    have cnt := coface_count g c r t three
    dsimp only at cnt
    have kt : (required g c t).card = if c∈tri then 2 else 3 := required_size g c xy xz yz
    simp only [needed_ordinary g c r t ordinary,kt] at cnt
    change (cofaces g c r t).card = (if c∉star then (25-(if c∈tri then 2 else 3)).choose (3-(if c∈tri then 2 else 3)) else 0) at cnt
    by_cases hs : c∈star <;> by_cases hi : c∈tri <;> simp only [hs,hi,mem_inter,true_and,false_and,not_true_eq_false,not_false_eq_true,ite_true,ite_false] at cnt ⊢ <;> norm_num [Nat.choose] at cnt ⊢ <;> first | omega | simp [cnt]
  have total := congrArg (fun h : C → Nat => ∑ c, h c) (funext term)
  dsimp only at total
  simp only [sum_add_distrib,← mul_sum,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,Fintype.card_fin,card_univ] at total
  simp [starCard,triCard] at total
  change _ + 22*(colors g (insert r t)).card = 114
  rw [both]
  change (∑ c : C, (cofaces g c r t).card) + 22*(star ∩ tri).card = 114
  omega

def ordinarySixes (g : G) (r : V) : Sets := ((univ : Finset V).powersetCard 6).filter
  (fun s => r∉s ∧ (closingColors g s).Nonempty)

private theorem per_color_sum (g : G) (r : V) (t : Finset V) :
    (∑ c : C, (cofaces g c r t).card) =
      ∑ s ∈ ordinarySixes g r, if t⊆s then (closingColors g s).card else 0 := by
  classical
  have eq (c : C) : cofaces g c r t = (ordinarySixes g r).filter (fun s => c∈closingColors g s ∧ t⊆s) := by
    ext s
    simp only [cofaces,ordinarySixes,mem_filter]
    exact ⟨fun ⟨sz,hr,hc,ht⟩ => ⟨⟨sz,hr,⟨c,hc⟩⟩,hc,ht⟩,
      fun ⟨⟨sz,hr,_⟩,hc,ht⟩ => ⟨sz,hr,hc,ht⟩⟩
  simp_rw [eq,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  by_cases h : t⊆s <;> simp [h,sum_ite_mem]

/-- Exact total labeled rooted-triple incidence for all ordinary closed
six-sets. Rooted triples are counted once in each six-set even if distinct
matching colors produce the same triple. -/
theorem total_incidence (g : G) (r : V) :
    (∑ s ∈ ordinarySixes g r, (closingColors g s).card*(intrinsicTriples g r s).card) +
      22*1275 = 114 * atVertex (blocks g) (fun _ => 1) r := by
  classical
  let marks := (blocks g).filter (r∈·)
  have step (b) (hb : b∈marks) := by
    obtain ⟨inBlocks,root⟩ := mem_filter.mp hb
    have each := through_one g r (b.erase r) (not_mem_erase _ _) (by rw [card_erase_of_mem root,four g b inBlocks])
    rw [insert_erase root,per_color_sum] at each
    exact each
  have inside (s : Finset V) : marks.filter (fun b => b.erase r ⊆ s) = interiorMarks g r s := by
    ext b
    simp only [marks,interiorMarks,mem_filter,and_assoc]
  have bySet (s) : (∑ b ∈ marks, if b.erase r ⊆ s then (closingColors g s).card else 0) =
      (closingColors g s).card*(intrinsicTriples g r s).card := by
    rw [← sum_filter,inside,intrinsic_card]
    simp [Nat.mul_comm]
  have byRoot : marks.card = atVertex (blocks g) (fun _ => 1) r := by simp only [marks,atVertex,card_filter]
  have weighted : (∑ b ∈ marks, labels g b) = 1275 := by simpa only [marks,sum_filter,atVertex] using total_labels g r
  have sumAll := sum_congr rfl step
  rw [sum_add_distrib,← mul_sum,weighted,sum_comm] at sumAll
  simp_rw [bySet] at sumAll
  simpa [byRoot,Nat.mul_comm] using sumAll

#print axioms total_incidence

#print axioms through_one
#print axioms coface_count
end
end WildNumber.RootTripleCofaces
