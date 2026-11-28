import Factors

namespace WildSieve.PaletteFrames15
open Finset
variable {V C : Type} [LinearOrder V]
variable (F : Factor V C)

omit [LinearOrder V] in
private theorem twice_mate (c : C) (v : V) : F.f c (F.f c v)=v := F.invol c v

private def paired (c : C) (B : Finset V) := B.filter (fun x => F.f c x ∈ B)

private theorem paired_card (c : C) (B : Finset V) :
    (paired F c B).card = 2 * Inside F c B := by
  have hc : Closed (F.f c) (paired F c B) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2, by simpa only [twice_mate] using (mem_filter.mp hx).1⟩
  have eq : lowerEnds (F.f c) (paired F c B) = lowerEnds (F.f c) B := by
    ext x
    simp [lowerEnds, paired, twice_mate, and_comm, and_left_comm, and_assoc]
  simpa only [eq, Inside] using closed_size (F.invol c) (F.moving c) hc

omit [LinearOrder V] in
private theorem mate_iff (c : C) (a b : V) : F.f c a = b ↔ a = F.f c b :=
  ⟨fun h => by rw [← h, F.invol], fun h => by rw [h,F.invol]⟩

private theorem inside_insert (c : C) {B : Finset V} {x : V} (hx : x ∉ B) :
    Inside F c (insert x B) = Inside F c B + if F.f c x ∈ B then 1 else 0 := by
  classical
  by_cases hit : F.f c x ∈ B
  · have eq : paired F c (insert x B) = insert x (insert (F.f c x) (paired F c B)) := by
      ext y
      simp only [paired, mem_filter, mem_insert, mate_iff F c y x]
      constructor
      · rintro ⟨(rfl|hy),hm⟩
        · exact Or.inl rfl
        · exact Or.inr (hm.imp_right (fun h => ⟨hy,h⟩))
      · rintro (rfl|rfl|⟨hy,hm⟩)
        · exact ⟨Or.inl rfl,Or.inr hit⟩
        · exact ⟨Or.inr hit,Or.inl rfl⟩
        · exact ⟨Or.inr hy,Or.inr hm⟩
    have h1 : F.f c x ∉ paired F c B := by simp [paired,twice_mate,hx]
    have h2 : x ∉ insert (F.f c x) (paired F c B) := by simp [paired,F.moving,hx]
    have h := congrArg Finset.card eq
    rw [card_insert_of_not_mem h2,card_insert_of_not_mem h1,paired_card,paired_card] at h
    rw [if_pos hit]
    omega
  · have eq : paired F c (insert x B) = paired F c B := by
      ext y
      simp only [paired,mem_filter,mem_insert,mate_iff F c y x]
      constructor
      · rintro ⟨(rfl|h),(he|hm)⟩
        · exact False.elim ((F.moving c _) he)
        · exact False.elim (hit hm)
        · exact False.elim (hit (he ▸ h))
        · exact ⟨h,hm⟩
      · exact fun ⟨hy,hm⟩ => ⟨Or.inr hy,Or.inr hm⟩
    have h := congrArg Finset.card eq
    rw [paired_card,paired_card] at h
    rw [if_neg hit]
    omega

private def exposed (c : C) (B : Finset V) := B.image (F.f c) \ B

private theorem mem_exposed (c : C) {B : Finset V} {x : V} :
    x ∈ exposed F c B ↔ x ∉ B ∧ F.f c x ∈ B := by
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := mem_image.mp (mem_sdiff.mp h).1
    exact ⟨(mem_sdiff.mp h).2,(mate_iff F c y x).1 eq ▸ hy⟩
  · rintro ⟨hx,hm⟩
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_,hm,F.invol c x⟩,hx⟩

private theorem exposed_card (c : C) (B : Finset V) :
    (exposed F c B).card + 2*Inside F c B = B.card := by
  classical
  have h : B.image (F.f c) ∩ B = paired F c B := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,e⟩ := mem_image.mp (mem_inter.mp hx).1
      exact mem_filter.mpr ⟨(mem_inter.mp hx).2,(mate_iff F c y x).1 e ▸ hy⟩
    · intro hx
      exact mem_inter.mpr ⟨mem_image.mpr ⟨_,(mem_filter.mp hx).2,F.invol c x⟩,(mem_filter.mp hx).1⟩
  have e := card_sdiff_add_card_inter (B.image (F.f c)) B
  rw [h,paired_card,card_image_of_injective _ (F.invol c).injective] at e
  exact e

/-- If none of five single-vertex deletions leaves exactly one internal edge,
    a matching has either zero or three edges on the six-point frame. -/
theorem deletion_rigidity (c : C) {B : Finset V} {z : V} (size : B.card=6)
    (no_one : ∀ x ∈ B, x ≠ z → Inside F c (B.erase x) ≠ 1) :
    Inside F c B=0 ∨ Inside F c B=3 := by
  classical
  have pairedSize := paired_card F c B
  have budget := ends_bound (F.invol c) B
  change 2*Inside F c B ≤ B.card at budget
  by_cases h1 : Inside F c B=1
  · have small := card_insert_le z (paired F c B)
    obtain ⟨x,xb,out⟩ := not_subset.mp (show ¬B ⊆ insert z (paired F c B) by
      intro h
      have := card_le_card h
      omega)
    have neq : x≠z := fun e => out (e ▸ mem_insert_self _ _)
    have miss : F.f c x ∉ B := fun hit => out (mem_insert_of_mem (mem_filter.mpr ⟨xb,hit⟩))
    have ins := inside_insert F c (B := B.erase x) (x := x) (not_mem_erase x B)
    rw [insert_erase xb,if_neg (fun h => miss (mem_of_mem_erase h))] at ins
    exact False.elim (no_one x xb neq (by omega))
  · by_cases h2 : Inside F c B=2
    · have count : 1 < (paired F c B).card := by omega
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp count
      obtain ⟨x,hx,ne⟩ : ∃ x ∈ paired F c B, x≠z := by
        by_cases e : a=z
        · exact ⟨b,hb,fun v => ab (e.trans v.symm)⟩
        · exact ⟨a,ha,e⟩
      have xb := (mem_filter.mp hx).1
      have hit : F.f c x ∈ B.erase x :=
        mem_erase.mpr ⟨(F.moving c x).symm,(mem_filter.mp hx).2⟩
      have ins := inside_insert F c (B := B.erase x) (x := x) (not_mem_erase x B)
      rw [insert_erase xb,if_pos hit] at ins
      exact False.elim (no_one x xb ne (by omega))
    · omega

variable [Fintype C] [Fintype V]

private def classOf (B : Finset V) (i : ℕ) := univ.filter (fun c => Inside F c B=i)

private def forbiddenVertices (B : Finset V) :=
  (classOf F B 2).biUnion (fun c => exposed F c B)

private def closedPairs (c : C) (U : Finset V) :=
  (lowerEnds (F.f c) U).image (fun x => ({x,F.f c x} : Finset V))

omit [Fintype C] [Fintype V] in
private theorem closedPair_mem (c : C) {x y : V} {U : Finset V}
    (xU : x∈U) (yU : y∈U) (hit : F.f c x=y) :
    ({x,y} : Finset V) ∈ closedPairs F c U := by
  have q := F.moving c x
  rw [hit] at q
  rcases lt_or_gt_of_ne q with lt|gt
  · exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xU,hit ▸ lt,hit ▸ yU⟩,by rw [hit]⟩
  · have back : F.f c y=x := hit ▸ F.invol c x
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨yU,back ▸ gt,back ▸ xU⟩,by rw [back,pair_comm]⟩

omit [Fintype V] in
private theorem five_count (B : Finset V) (size : B.card=5) :
    (classOf F B 1).card + 2*(classOf F B 2).card=10 := by
  classical
  have count := sum_inside F B
  rw [size] at count
  have each (c : C) : Inside F c B =
      (if Inside F c B=1 then 1 else 0) + 2*(if Inside F c B=2 then 1 else 0) := by
    have cap := ends_bound (F.invol c) B
    change 2*Inside F c B ≤ B.card at cap
    split_ifs <;> omega
  have both := sum_congr (s₁:=univ) rfl (fun c _ => each c)
  rw [count,sum_add_distrib,← mul_sum] at both
  simpa [classOf] using both.symm

/-- At least three pairs extend a five-set unless it has five double colors
    with five different external partners. -/
theorem extensions {B : Finset V} (order : Fintype.card V=16) (size : B.card=5)
    (room : (classOf F B 2).card≤4 ∨ (forbiddenVertices F B).card≤4) :
    3 ≤ ((Bᶜ.powersetCard 2).filter (fun Q => ∀ c, Inside F c (B ∪ Q)≤2)).card := by
  classical
  let D := classOf F B 2
  let S := classOf F B 1
  let P := forbiddenVertices F B
  let U := (univ \ B) \ P
  let bad := S.biUnion (fun c => (exposed F c B).powersetCard 2) ∪
    D.biUnion (fun c => closedPairs F c U)
  have used := five_count F B size
  change S.card + 2*D.card=10 at used
  have ep (c) (hc : c∈D) : (exposed F c B).card=1 := by
    have := exposed_card F c B
    have v := (mem_filter.mp hc).2
    change Inside F c B=2 at v
    omega
  have ps : P.card≤D.card := calc
    P.card ≤ ∑ c∈D, (exposed F c B).card := card_biUnion_le
    _ = D.card := by simp [sum_congr rfl (fun c hc => ep c hc)]
  have pp : P ⊆ univ \ B := by
    intro x hx
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_exposed F c).mp hc |>.1⟩
  have uSize : U.card=11-P.card := by simp [U, card_sdiff pp,card_sdiff (subset_univ B),order,size]
  have ss : (S.biUnion (fun c => (exposed F c B).powersetCard 2)).card ≤ S.card*3 := by
    apply card_biUnion_le.trans
    calc
      _ = ∑ _c∈S, 3 := by
        apply sum_congr rfl
        intro c hc
        have h := exposed_card F c B
        have v := (mem_filter.mp hc).2
        change Inside F c B=1 at v
        have e : (exposed F c B).card=3 := by omega
        rw [card_powersetCard,e]
        decide
      _ ≤ S.card*3 := by simp [Nat.mul_comm]
  have dd : (D.biUnion (fun c => closedPairs F c U)).card ≤ D.card*(U.card/2) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _c∈D, U.card/2 := by
        apply sum_le_sum
        intro c hc
        have h := ends_bound (F.invol c) U
        apply card_image_le.trans
        omega
      _ = D.card*(U.card/2) := by simp
  have sumBad := (card_union_le _ _).trans (Nat.add_le_add ss dd)
  change bad.card ≤ _ at sumBad
  have subset : U.powersetCard 2 \ bad ⊆
      (Bᶜ.powersetCard 2).filter (fun Q => ∀ c, Inside F c (B ∪ Q)≤2) := by
    intro Q hQ
    obtain ⟨mem,avoid⟩ := mem_sdiff.mp hQ
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp mem
    have loc {x} (hx : x∈Q) : x∉B ∧ x∉P :=
      ⟨(mem_sdiff.mp (mem_sdiff.mp (sub hx)).1).2,(mem_sdiff.mp (sub hx)).2⟩
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (loc hx).1,sz⟩,?_⟩
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp sz
    have xQ := mem_insert_self x ({y} : Finset V)
    have yQ := mem_insert_of_mem (mem_singleton_self y) (b:=x)
    have xB := (loc xQ).1
    have yB := (loc yQ).1
    intro c
    have ins1 := inside_insert F c yB
    have ins2 := inside_insert F c (B:=insert y B) (x:=x) (by simp [xy,xB])
    have un : B ∪ ({x,y} : Finset V) = insert x (insert y B) := by ext a; simp; tauto
    rw [un,ins2,ins1]
    have budget := ends_bound (F.invol c) B
    change 2*Inside F c B≤B.card at budget
    by_cases two : Inside F c B=2
    · have cd : c∈D := mem_filter.mpr ⟨mem_univ _,two⟩
      have no {v} (hv : v∈({x,y} : Finset V)) : F.f c v∉B := fun e =>
        (loc hv).2 (mem_biUnion.mpr ⟨c,cd,(mem_exposed F c).2 ⟨(loc hv).1,e⟩⟩)
      have separate : F.f c x ≠ y := fun e => avoid (mem_union_right _
        (mem_biUnion.mpr ⟨c,cd,closedPair_mem F c (sub xQ) (sub yQ) e⟩))
      simp [no xQ,no yQ,separate,two]
    · by_cases one : Inside F c B=1
      · have cs : c∈S := mem_filter.mpr ⟨mem_univ _,one⟩
        have both : ¬(F.f c x∈B ∧ F.f c y∈B) := by
          rintro ⟨hx,hy⟩
          apply avoid
          apply mem_union_left
          apply mem_biUnion.mpr
          refine ⟨c,cs,mem_powersetCard.mpr ⟨?_,card_pair xy⟩⟩
          intro a ha
          rcases mem_insert.mp ha with rfl|h
          · exact (mem_exposed F c).2 ⟨xB,hx⟩
          · obtain rfl := mem_singleton.mp h
            exact (mem_exposed F c).2 ⟨yB,hy⟩
        have mate : F.f c y∈B → F.f c x≠y := by
          intro hit eq
          exact xB (by simpa only [← eq,twice_mate] using hit)
        simp only [mem_insert]
        split_ifs <;> simp_all
      · split_ifs <;> omega
  have good := card_le_card subset
  have all := card_le_card (show U.powersetCard 2 ⊆
      (U.powersetCard 2 \ bad) ∪ bad by intro x hx; by_cases hb : x∈bad <;> simp [hb,hx])
  have bound := all.trans (card_union_le _ _)
  rw [card_powersetCard,uSize] at bound
  change D.card≤4 ∨ P.card≤4 at room
  have num : ∀ k p : Fin 6, p.val≤k.val → (k.val≤4 ∨ p.val≤4) →
      3 + (10-2*k.val)*3 + k.val*((11-p.val)/2) ≤ (11-p.val).choose 2 := by decide
  have h := num ⟨D.card,by omega⟩ ⟨P.card,by omega⟩ ps room
  change 3+(10-2*D.card)*3+D.card*((11-P.card)/2) ≤ (11-P.card).choose 2 at h
  rw [uSize] at sumBad
  omega


/-- For any five prescribed ordinary points, four of them and the root
    admit at least three distinct extensions to an admissible seven-set. -/
theorem four_of_five (order : Fintype.card V=16) {M : Finset V} {z : V}
    (size : M.card=5) (outside : z∉M) :
    ∃ x∈M, 3 ≤ ((((insert z M).erase x)ᶜ.powersetCard 2).filter
      (fun Q => ∀ c, Inside F c ((insert z M).erase x ∪ Q)≤2)).card := by
  classical
  let B := insert z M
  have six : B.card=6 := by rw [show B=insert z M from rfl,card_insert_of_not_mem outside,size]
  have member {x} (hx : x∈M) : x∈B := mem_insert_of_mem hx
  have five {x} (hx : x∈M) : (B.erase x).card=5 := by rw [card_erase_of_mem (member hx),six]
  by_cases found : ∃ x∈M, (classOf F (B.erase x) 2).card≤4
  · obtain ⟨x,hx,good⟩ := found
    exact ⟨x,hx,extensions F order (five hx) (Or.inl good)⟩
  have none {x} (hx : x∈M) : classOf F (B.erase x) 1=∅ := by
    have no : ¬(classOf F (B.erase x) 2).card≤4 := fun n => found ⟨x,hx,n⟩
    have cnt := five_count F (B.erase x) (five hx)
    apply card_eq_zero.mp
    omega
  have rigid (c : C) : Inside F c B=0 ∨ Inside F c B=3 := by
    apply deletion_rigidity F c (z:=z) six
    intro x xb xz eq
    have xm := (mem_insert.mp xb).resolve_left xz
    have hc : c∈classOf F (B.erase x) 1 := mem_filter.mpr ⟨mem_univ _,eq⟩
    simp [none xm] at hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<M.card by omega)
  refine ⟨x,hx,extensions F order (five hx) (Or.inr ?_)⟩
  have sub : forbiddenVertices F (B.erase x) ⊆ {x} := by
    intro y hy
    obtain ⟨c,hc,hy⟩ := mem_biUnion.mp hy
    have double := (mem_filter.mp hc).2
    change Inside F c (B.erase x)=2 at double
    have le := inside_mono F c (erase_subset x B)
    have three := (rigid c).resolve_left (by omega)
    have cover : paired F c B=B := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      change B.card ≤ (paired F c B).card
      rw [paired_card,six,three]
    obtain ⟨v,hv,eq⟩ := mem_image.mp (mem_sdiff.mp hy).1
    have vin := mem_of_mem_erase hv
    have vm : v∈paired F c B := by rwa [cover]
    have inB : y ∈ B := by rw [← eq]; exact (mem_filter.mp vm).2
    have out := (mem_sdiff.mp hy).2
    apply mem_singleton.mpr
    exact Classical.byContradiction (fun h => out (mem_erase.mpr ⟨h,inB⟩))
  have cap := card_le_card sub
  rw [card_singleton] at cap
  change (forbiddenVertices F (B.erase x)).card≤4
  omega

#print axioms deletion_rigidity
#print axioms extensions
#print axioms four_of_five

end WildSieve.PaletteFrames15
