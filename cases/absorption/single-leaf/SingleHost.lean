import MarkedLayouts

namespace WildSieve.SingleLeaf
open Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

def middle (t : Nat) := (range (t-1)).filter fun j => 2≤j
abbrev Tests (I : Type) := (I × Bool) ⊕ Bool

noncomputable def target (cut : I → Finset V) (K : Blocks V) :
    Tests I → Finset (Layout (univ : Finset V))
  | .inl (i,false) => sealEvent (cut i)
  | .inl (i,true) => restrictedSeal (markedLayouts K (cut i))
  | .inr _ => restrictedSeal (markedLayouts K (univ : Finset V))

theorem block_of_one (L : Layout (univ : Finset V)) (Y : Finset V) (sz : Y.card=3)
    (hit : L∈sealEvent Y) : Y∈L.val := by
  obtain ⟨M,ml⟩ := mem_seal.mp hit
  have count := M.property.1.card_vertices
  rw [M.property.2,sz] at count
  obtain ⟨T,tm⟩ := card_pos.mp (show 0<M.val.card by omega)
  have sub : T⊆Y := M.property.2 ▸ block_sub tm
  have eq := eq_of_subset_of_card_le sub (by rw [M.property.1.size _ tm,sz])
  exact eq ▸ ml tm

theorem host_from_one (L : Layout (univ : Finset V)) (cut : I → Finset V) (K : Blocks V)
    (few : (LeafSieve.hits (target cut K) L).card≤1) :
    ∃ T∈L.val,T∉K ∧ ∀ i,L∈sealEvent (cut i) → T⊆cut i := by
  classical
  let e := target cut K
  have unique (i j : Tests I) (hi : L∈e i) (hj : L∈e j) : i=j :=
    card_le_one.mp few i (mem_filter.mpr ⟨mem_univ _,hi⟩) j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  by_cases hit : ∃ i,L∈sealEvent (cut i)
  · obtain ⟨i,hi⟩ := hit
    obtain ⟨M,sub⟩ := mem_seal.mp hi
    have no : ¬M.val⊆K := by
      intro all
      have second : L∈e (.inl (i,true)) :=
        mem_biUnion.mpr ⟨M,marked_mem.mpr all,mem_occurs.mpr sub⟩
      have ne := unique (.inl (i,false)) (.inl (i,true)) hi second
      exact Bool.false_ne_true (congrArg Prod.snd (Sum.inl.inj ne))
    obtain ⟨T,tm,tk⟩ := Finset.not_subset.mp no
    refine ⟨T,sub tm,tk,fun j hj => ?_⟩
    have eq := unique (.inl (i,false)) (.inl (j,false)) hi hj
    have ij : i=j := congrArg Prod.fst (Sum.inl.inj eq)
    rw [←ij]
    exact M.property.2 ▸ block_sub tm
  · have no : ¬L.val⊆K := by
      intro all
      have both (b : Bool) : L∈e (.inr b) :=
        mem_biUnion.mpr ⟨L,marked_mem.mpr all,mem_occurs.mpr (Subset.rfl)⟩
      have ne := unique (.inr false) (.inr true) (both _) (both _)
      exact Bool.false_ne_true (Sum.inr.inj ne)
    obtain ⟨T,tm,tk⟩ := Finset.not_subset.mp no
    exact ⟨T,tm,tk,fun i hi => False.elim (hit ⟨i,hi⟩)⟩

theorem host_for_levels (t : Nat) (order : Fintype.card V=3*t) (K : Blocks V)
    (bad : Nat → Blocks V) (size : ∀ j,∀ X∈bad j,X.card=3*j)
    (last : ∀ X∈bad (t-1),Xᶜ∈K)
    (L : Layout (univ : Finset V))
    (short : ∀ X∈bad 1,L∉sealEvent X)
    (few : (LeafSieve.hits (target (@scope V (middle t) bad) K) L).card≤1) :
    ∃ p : V,∀ j,0<j → j<t → ∀ X∈bad j,L∈sealEvent X → p∈X := by
  classical
  obtain ⟨T,tl,tk,all⟩ := host_from_one L _ K few
  obtain ⟨p,pt⟩ := card_pos.mp (show 0<T.card by rw [L.property.1.size _ tl]; decide)
  refine ⟨p,fun j pos lt X hx hit => ?_⟩
  by_cases one : j=1
  · exact False.elim (short X (one ▸ hx) hit)
  by_cases endLevel : j=t-1
  · have sz : Xᶜ.card=3 := by rw [card_compl,order,size j X hx]; omega
    have xc := block_of_one L Xᶜ sz ((LeafSieve.seal_complement X) ▸ hit)
    have diff : T≠Xᶜ := fun eq => tk (eq ▸ last X (endLevel ▸ hx))
    exact not_not.mp (fun no => disjoint_left.mp (L.property.1.separate _ tl _ xc diff) pt (mem_compl.mpr no))
  · let i : Events (middle t) bad := ⟨⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩⟩,X,hx⟩
    exact (all i hit) pt

end WildSieve.SingleLeaf
