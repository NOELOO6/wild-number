import LeafHost

namespace WildSieve.SingleLeaf
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
noncomputable def markedLayouts (K : Blocks V) (U : Finset V) : Finset (Layout U) :=
  univ.filter fun L => L.val⊆K

theorem marked_mem {K : Blocks V} {U : Finset V} {L : Layout U} :
    L∈markedLayouts K U ↔ L.val⊆K := by classical simp [markedLayouts]

/-- Deleting a specified marked block embeds the allowed layouts in the
allowed layouts of its complement. -/
theorem marked_peel (K : Blocks V) (U T : Finset V) :
    ((markedLayouts K U).filter (fun D => T∈D.val)).card ≤ (markedLayouts K (U\T)).card := by
  classical
  let A := (markedLayouts K U).filter (fun D => T∈D.val)
  let one : Blocks V := {T}
  have vs : vertices one=T := vertices_singleton _
  let peel (D : A) : Layout (U\T) := ⟨D.val.val \ one,D.val.property.1.sub sdiff_subset,by
    rw [D.val.property.1.remove (singleton_subset_iff.mpr (mem_filter.mp D.property).2),
      D.val.property.2,vs]⟩
  have inject : Function.Injective peel := by
    intro D F eq
    have a : one⊆D.val.val := singleton_subset_iff.mpr (mem_filter.mp D.property).2
    have b : one⊆F.val.val := singleton_subset_iff.mpr (mem_filter.mp F.property).2
    have same : D.val.val\one=F.val.val\one := congrArg Subtype.val eq
    apply Subtype.ext
    apply Subtype.ext
    rw [←union_sdiff_of_subset a,←union_sdiff_of_subset b,same]
  have ok (D : A) : peel D∈markedLayouts K (U\T) :=
    marked_mem.mpr (sdiff_subset.trans (marked_mem.mp (mem_filter.mp D.property).1))
  have h := card_le_card_of_injOn (s:=(univ : Finset A)) peel (fun D _ => ok D) inject.injOn
  simpa only [card_univ,Fintype.card_coe,A] using h

def markedWays (degree : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j+1 => degree (3*(j+1))*markedWays degree j

theorem marked_bound (K : Blocks V) (degree : Nat → Nat)
    (cap : ∀ U z,z∈U → (active K U z).card≤degree U.card)
    (j : Nat) (U : Finset V) (size : U.card=3*j) :
    (markedLayouts K U).card≤markedWays degree j := by
  classical
  induction j generalizing U with
  | zero =>
    apply (markedLayouts K U).card_le_univ.trans
    rw [card_layout 0 U size]
    exact le_rfl
  | succ j ih =>
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<U.card by omega)
    let H := active K U z
    let A := markedLayouts K U
    let row (T : Finset V) := A.filter (fun D => T∈D.val)
    have cover : A ⊆ H.biUnion row := by
      intro D hd
      obtain ⟨T,tm,zt⟩ := mem_biUnion.mp (show z∈vertices D.val by rwa [D.property.2])
      exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨marked_mem.mp hd tm,D.property.2 ▸ block_sub tm,zt⟩,
        mem_filter.mpr ⟨hd,tm⟩⟩
    have each (T) (h : T∈H) : (row T).card≤markedWays degree j := by
      by_cases has : (row T).Nonempty
      · obtain ⟨D,hd⟩ := has
        have sz := D.property.1.size _ (mem_filter.mp hd).2
        have sub := (mem_filter.mp h).2.1
        exact (marked_peel K U T).trans (ih (U\T) (by rw [card_sdiff sub,size,sz]; omega))
      · simp [not_nonempty_iff_eq_empty.mp has]
    apply ((card_le_card cover).trans card_biUnion_le).trans ((sum_le_sum each).trans ?_)
    rw [sum_const,nsmul_eq_mul,markedWays]
    exact Nat.mul_le_mul_right _ (size ▸ cap U z hz)

theorem two_blocks (K : Blocks V) (U : Finset V) (size : U.card=6) :
    2*(markedLayouts K U).card≤(K.filter (·⊆U)).card := by
  classical
  let S := K.filter (·⊆U)
  let A := markedLayouts K U
  have per (D : Layout U) (hd : D∈A) : (S.filter (·∈D.val)).card=2 := by
    have eq : S.filter (·∈D.val)=D.val := by
      ext T
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_filter.mpr
        ⟨marked_mem.mp hd h,D.property.2 ▸ block_sub h⟩,h⟩⟩
    have ct := D.property.1.card_vertices
    rw [D.property.2,size] at ct
    rw [eq]
    omega
  have single (T) (ht : T∈S) : (A.filter (fun D => T∈D.val)).card≤1 := by
    by_cases non : (A.filter (fun D => T∈D.val)).Nonempty
    · obtain ⟨D,hd⟩ := non
      have sz := D.property.1.size _ (mem_filter.mp hd).2
      have sub := (mem_filter.mp ht).2
      apply (marked_peel K U T).trans ((markedLayouts K (U\T)).card_le_univ.trans ?_)
      rw [card_layout 1 _ (by rw [card_sdiff sub,size,sz])]
      decide
    · simp [not_nonempty_iff_eq_empty.mp non]
  have h : (∑ D∈A,(S.filter (·∈D.val)).card)=∑ T∈S,(A.filter (fun D => T∈D.val)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have b := h.le.trans (sum_le_sum single)
  simpa [sum_congr rfl per,nsmul_eq_mul,Nat.mul_comm,A,S] using b

end WildSieve.SingleLeaf
