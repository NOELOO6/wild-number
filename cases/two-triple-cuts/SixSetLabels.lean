import SixSetCycles
import SquareColorings

set_option maxRecDepth 16384

namespace WildNumber.SquareColorings
open Finset WildExact WildNumber.ManySquares
noncomputable section

def internalEdges (g : G) (s : Finset V) (c : C) : Sets := (edges g c).filter (· ⊆ s)

def closingColors (g : G) (s : Finset V) : Finset C :=
  univ.filter (fun c => ∀ x ∈ s, mate g c x ∈ s)

def interiorMarks (g : G) (r : V) (s : Finset V) : Sets :=
  (blocks g).filter (fun b => r ∈ b ∧ b.erase r ⊆ s)

private theorem internal_iff (g : G) (s : Finset V) (c : C) (e : Finset V) :
    e ∈ internalEdges g s c ↔ e ∈ edges g c ∧ e ⊆ s := mem_filter

private theorem closes_iff (g : G) (s : Finset V) (c : C) :
    c ∈ closingColors g s ↔ ∀ x ∈ s, mate g c x ∈ s := by simp [closingColors]

private theorem inside_iff (g : G) (s : Finset V) (r : V) (b : Finset V) :
    b ∈ interiorMarks g r s ↔ b ∈ blocks g ∧ r∈b ∧ b.erase r ⊆ s := mem_filter

private theorem disjoint_edge_colors (g : G) {c d : C} (ne : c ≠ d) :
    Disjoint (edges g c) (edges g d) := by
  apply disjoint_left.mpr
  intro e hc hd
  obtain ⟨v,_,rfl⟩ := mem_image.mp hc
  have eq := owner g d hd (in_edge g c v)
  have hm : mate g c v ∈ edge g d v := eq ▸ (by simp [edge])
  have same : mate g c v = mate g d v := by
    simpa [edge,(mate_spec g c v).1.symm] using hm
  exact ne (((mate_spec g c v).2.symm.trans (congrArg (g.paint v) same)).trans (mate_spec g d v).2)

private theorem closing_edges (g : G) (s : Finset V) (hs : s.card=6) {c : C}
    (hc : c ∈ closingColors g s) : (internalEdges g s c).card=3 := by
  classical
  let E := internalEdges g s c
  have union : E.biUnion id = s := by
    apply Finset.ext
    intro x
    rw [Finset.mem_biUnion]
    change (∃ e ∈ E, x ∈ e) ↔ x ∈ s
    constructor
    · rintro ⟨e,he,hx⟩
      exact ((internal_iff g s c e).mp he).2 hx
    · intro hx
      refine ⟨edge g c x,(internal_iff g s c _).mpr ⟨edges_mem g c x,?_⟩,in_edge g c x⟩
      exact insert_subset hx (singleton_subset_iff.mpr ((closes_iff g s c).mp hc x hx))
  have dis : E.toSet.PairwiseDisjoint id := by
    intro e he f hf hne
    exact exclusive g c ((internal_iff g s c e).mp he).1 ((internal_iff g s c f).mp hf).1 hne
  have sizes : (∑ e ∈ E, e.card) = E.card*2 := by
    calc ∑ e ∈ E, e.card = ∑ _ ∈ E, 2 :=
           sum_congr rfl (fun e he => all_edge_sizes g c ((internal_iff g s c e).mp he).1)
         _ = _ := by simp
  have h := card_biUnion dis
  rw [union] at h
  change s.card = ∑ e ∈ E, e.card at h
  change E.card=3
  omega

/-- Distinct intrinsic triples inside an ordinary six-set use distinct
internal edges of colors outside the set of closing colors. Each closing
color already occupies three of the fifteen available edges. -/
theorem sixset_root_capacity (g : G) (r : V) (s : Finset V) (hs : s.card=6)
    (ordinary : r ∉ s) :
    (interiorMarks g r s).card + 3*(closingColors g s).card ≤ 15 := by
  classical
  let good := closingColors g s
  let openColors := (univ : Finset C) \ good
  let E := internalEdges g s
  let marks (c : C) := (E c).image (fun e => edge g c r ∪ e)
  have covering : interiorMarks g r s ⊆ openColors.biUnion marks := by
    intro b hb
    obtain ⟨hb,hr,sub⟩ := (inside_iff g s r b).mp hb
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp ((through_iff g c r).mpr ⟨hc,hr⟩)
    have dis := exclusive g c (mem_erase.mp he).2 (edges_mem g c r) (mem_erase.mp he).1
    have inside : mate g c r ∈ s := sub (mem_erase.mpr
      ⟨(mate_spec g c r).1.symm,mem_union_left _ (by simp [edge])⟩)
    have notClosing : c ∉ good := by
      intro h
      have ret := (closes_iff g s c).mp h (mate g c r) inside
      exact ordinary (mate_involutive g c r ▸ ret)
    refine mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨mem_univ _,notClosing⟩,
      mem_image.mpr ⟨e,(internal_iff g s c e).mpr ⟨(mem_erase.mp he).2,?_⟩,rfl⟩⟩
    intro x hx
    refine sub (mem_erase.mpr ⟨?_,mem_union_right _ hx⟩)
    rintro rfl
    exact disjoint_left.mp dis hx (in_edge g c x)
  have bound : (interiorMarks g r s).card ≤ ∑ c ∈ openColors, (E c).card :=
    (card_le_card covering).trans (card_biUnion_le.trans
      (sum_le_sum fun c _ => card_image_le))
  have closedCount : (∑ c ∈ good, (E c).card) = 3*good.card := by
    calc ∑ c ∈ good, (E c).card = ∑ _ ∈ good, 3 :=
           sum_congr rfl (fun c h => closing_edges g s hs h)
         _ = _ := by simp [Nat.mul_comm]
  have parts : Disjoint openColors good := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have allColors : openColors ∪ good = univ := sdiff_union_of_subset (subset_univ _)
  have sumAll := sum_union parts (f := fun c => (E c).card)
  rw [allColors] at sumAll
  change (∑ c, (E c).card) = (∑ c ∈ openColors, (E c).card) + (∑ c ∈ good, (E c).card) at sumAll
  have dis : (univ : Finset C).toSet.PairwiseDisjoint E := by
    intro c _ d _ ne
    exact (disjoint_edge_colors g ne).mono (filter_subset _ _) (filter_subset _ _)
  have cap : univ.biUnion E ⊆ s.powersetCard 2 := by
    intro e he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨((internal_iff g s c e).mp hc).2,all_edge_sizes g c ((internal_iff g s c e).mp hc).1⟩
  have total := card_le_card cap
  rw [card_biUnion dis,card_powersetCard,hs] at total
  change (∑ c, (E c).card) ≤ 15 at total
  change (interiorMarks g r s).card + 3*good.card ≤ 15
  omega

#print axioms sixset_root_capacity
end
end WildNumber.SquareColorings
