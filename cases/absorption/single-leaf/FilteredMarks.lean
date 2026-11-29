import SingleExact
import WeightedLayouts

namespace WildSieve.SingleLeaf
open Finset PartitionMoments
variable {V : Type} [Fintype V] [DecidableEq V]

/-- With the inside subdivision prescribed, all other blocks must still
    avoid the forbidden family in the complementary region. -/
theorem filtered_mark (H : Blocks V) (X : Finset V) (K : Finset (Layout X)) :
    (FilteredCuts.layouts H ∅ univ∩restrictedSeal K).card ≤ K.card*avoiding H Xᶜ := by
  classical
  let R := (univ : Finset V)\X
  let good := FilteredCuts.layouts H ∅ R
  let glue := glueParts univ X (subset_univ X)
  have sub : FilteredCuts.layouts H ∅ univ∩restrictedSeal K⊆(K ×ˢ good).map glue := by
    intro L hl
    obtain ⟨clean,hit⟩ := mem_inter.mp hl
    obtain ⟨M,mk,mh⟩ := mem_biUnion.mp hit
    have inc := mem_occurs.mp mh
    let N : Layout R := ⟨L.val\M.val,L.property.1.sub sdiff_subset,by
      rw [L.property.1.remove inc,L.property.2,M.property.2]⟩
    have ng : N∈good := FilteredCuts.mem_layouts.mpr (fun T ht => FilteredCuts.mem_layouts.mp clean T (sdiff_subset ht))
    exact mem_map.mpr ⟨(M,N),mem_product.mpr ⟨mk,ng⟩,Subtype.ext (union_sdiff_of_subset inc)⟩
  have h := card_le_card sub
  rw [card_map,card_product] at h
  simpa [good,R,←MomentBounds.avoiding_card,←compl_eq_univ_sdiff] using h

private theorem full_mark (H K : Blocks V) :
    (FilteredCuts.layouts H ∅ univ∩restrictedSeal (markedLayouts K (univ : Finset V))).card≤
      (markedLayouts K (univ : Finset V)).card := by
  have le := filtered_mark H univ (markedLayouts K univ)
  rw [compl_univ] at le
  have small : avoiding H (∅ : Finset V)≤1 := by
    rw [MomentBounds.avoiding_card]
    exact (FilteredCuts.layouts H ∅ (∅ : Finset V)).card_le_univ.trans (by rw [card_layout 0 _ (by simp)]; decide)
  exact le.trans (by simpa using Nat.mul_le_mul_left (markedLayouts K (univ : Finset V)).card small)

theorem filtered_host_with (t : Nat) (order : Fintype.card V=3*t) (bad : Nat → Blocks V) (K : Blocks V)
    (size : ∀ j,∀ X∈bad j,X.card=3*j) (last : ∀ X∈bad (t-1),Xᶜ∈K)
    (plainCost : ℚ) (covered : Nat → Nat) (allMarked : Nat)
    (plain : (∑ i : Events (middle t) bad,((FilteredCuts.layouts (bad 1) ∅ univ∩sealEvent (scope i)).card : ℚ))≤plainCost)
    (inside : ∀ j∈middle t,(∑ X∈bad j,(markedLayouts K X).card)≤covered j)
    (full : (markedLayouts K (univ : Finset V)).card≤allMarked)
    (cost : Nat → ℚ) (nn : ∀ j≤t,0≤cost j)
    (upper : ∀ j≤t,∀ U : Finset V,U.card=3*j → (avoiding (bad 1) U : ℚ)≤cost j)
    (low : ℚ) (lower : low≤(avoiding (bad 1) (univ : Finset V) : ℚ))
    (budget : plainCost +
      (∑ j∈middle t,(covered j : ℚ)*cost (t-j)) +2*(allMarked : ℚ)<2*low) :
    ∃ (L : Layout (univ : Finset V)) (p : V),∀ j,0<j → j<t → ∀ X∈bad j,L∈sealEvent X → p∈X := by
  classical
  let A := FilteredCuts.layouts (bad 1) ∅ (univ : Finset V)
  let M := middle t
  let cut := @scope V M bad
  let e := target cut K
  let price (i : Tests (Events M bad)) : ℚ := (A∩e i).card
  have jt (j) (h : j∈M) : j≤t := by have b := mem_range.mp (mem_filter.mp h).1; omega
  have marked : (∑ i : Events M bad,price (.inl (i,true)))≤∑ j∈M,(covered j : ℚ)*cost (t-j) := by
    rw [Fintype.sum_sigma,←sum_attach M]
    apply sum_le_sum
    intro j _
    have each (X : ↥(bad j.val)) : price (.inl (⟨j,X⟩,true))≤(markedLayouts K X.val).card*cost (t-j.val) := by
      have sz := size _ _ X.property
      have le := jt j.val j.property
      have cs : X.valᶜ.card=3*(t-j.val) := by rw [card_compl,order,sz]; omega
      exact (show price (.inl (⟨j,X⟩,true))≤((markedLayouts K X.val).card : ℚ)*avoiding (bad 1) X.valᶜ by
        change ((FilteredCuts.layouts (bad 1) ∅ univ∩restrictedSeal (markedLayouts K X.val)).card : ℚ)≤_
        exact_mod_cast filtered_mark (bad 1) X.val (markedLayouts K X.val)).trans
          (mul_le_mul_of_nonneg_left (upper _ (Nat.sub_le ..) X.valᶜ cs) (Nat.cast_nonneg _))
    have row := sum_le_sum (s:=univ) (fun X _ => each X)
    rw [←sum_mul] at row
    apply row.trans
    apply mul_le_mul_of_nonneg_right _ (nn _ (Nat.sub_le ..))
    rw [←Nat.cast_sum]
    exact_mod_cast ((sum_attach (bad j.val) _).le.trans (inside j.val j.property))
  have finish (b : Bool) : price (.inr b)≤(allMarked : ℚ) := by
    change ((FilteredCuts.layouts (bad 1) ∅ univ∩restrictedSeal (markedLayouts K (univ : Finset V))).card : ℚ)≤_
    exact_mod_cast (full_mark (bad 1) K).trans full
  have total : (∑ i,price i)<2*(A.card : ℚ) := by
    have zero : (∑ i : Events M bad,price (.inl (i,false)))≤_ := plain
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,sum_add_distrib]
    rw [MomentBounds.avoiding_card] at lower
    linarith only [zero,marked,finish true,finish false,budget,lower]
  have exist : ∃ L∈A,(LeafSieve.hits e L).card≤1 := by
    apply Classical.byContradiction
    intro miss
    have per (L) (hl : L∈A) : 2≤(LeafSieve.hits e L).card := by
      have no : ¬(LeafSieve.hits e L).card≤1 := fun h => miss ⟨L,hl,h⟩
      omega
    have count := sum_le_sum per
    have eq : (∑ L∈A,(LeafSieve.hits e L).card)=∑ i,(A∩e i).card := by
      simp only [LeafSieve.hits,card_filter]; rw [sum_comm]; congr 1; funext i
      rw [←card_filter,filter_mem_eq_inter]
    rw [eq,sum_const,nsmul_eq_mul,Nat.mul_comm] at count
    change (∑ i,((A∩e i).card : ℚ))<2*(A.card : ℚ) at total
    exact (not_le_of_gt total) (by exact_mod_cast count)
  obtain ⟨L,hl,few⟩ := exist
  obtain ⟨p,good⟩ := host_for_levels t order K bad size last L
    (fun X hx hit => (FilteredCuts.mem_layouts.mp hl X (block_of_one L X (size 1 X hx) hit)).1 hx) few
  exact ⟨L,p,good⟩

theorem filtered_host (t : Nat) (order : Fintype.card V=3*t) (bad : Nat → Blocks V) (K : Blocks V)
    (size : ∀ j,∀ X∈bad j,X.card=3*j) (last : ∀ X∈bad (t-1),Xᶜ∈K)
    (num covered : Nat → Nat) (allMarked : Nat) (cnt : ∀ j,(bad j).card≤num j)
    (inside : ∀ j∈middle t,(∑ X∈bad j,(markedLayouts K X).card)≤covered j)
    (full : (markedLayouts K (univ : Finset V)).card≤allMarked)
    (cost : Nat → ℚ) (nn : ∀ j≤t,0≤cost j)
    (upper : ∀ j≤t,∀ U : Finset V,U.card=3*j → (avoiding (bad 1) U : ℚ)≤cost j)
    (low : ℚ) (lower : low≤(avoiding (bad 1) (univ : Finset V) : ℚ))
    (budget : (∑ j∈middle t,(num j : ℚ)*(cost j*cost (t-j))) +
      (∑ j∈middle t,(covered j : ℚ)*cost (t-j)) +2*(allMarked : ℚ)<2*low) :
    ∃ (L : Layout (univ : Finset V)) (p : V),∀ j,0<j → j<t → ∀ X∈bad j,L∈sealEvent X → p∈X := by
  apply filtered_host_with t order bad K size last _ covered allMarked _ inside full cost nn upper low lower budget
  exact LeafSieve.sum_price (bad 1) t order bad size cost num (middle t)
    (fun j h => by have b := mem_range.mp (mem_filter.mp h).1; omega) upper cnt nn

end WildSieve.SingleLeaf
