import FrozenStats

namespace WildPartners
open Finset WildSieve
variable {V C : Type} [LinearOrder V] [Fintype V]

/-- Outside endpoints of the color-c edges that cross the base. -/
def partners (F : Factor V C) (B : Finset V) (c : C) := forced (F.f c) B B

theorem outside_base (F : Factor V C) (B : Finset V) (c : C) :
    partners F B c ⊆ Bᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2

omit [Fintype V] in
theorem count (F : Factor V C) (B : Finset V) (c : C) :
    (partners F B c).card = B.card - 2 * Inside F c B :=
  external_size (F.invol c) (F.moving c) B

/-- For two colors, the number of common partners and the number of
    exterior points reached by neither differ by fixed incidence totals. -/
theorem common_partners (F : Factor V C) (B : Finset V) (a b : C) :
    (partners F B a ∩ partners F B b).card + Bᶜ.card =
    (Bᶜ \ (partners F B a ∪ partners F B b)).card +
      (B.card - 2 * Inside F a B) + (B.card - 2 * Inside F b B) := by
  have hun := card_union_add_card_inter (partners F B a) (partners F B b)
  have outside := card_sdiff_add_card_eq_card (union_subset (outside_base F B a) (outside_base F B b))
  rw [count F B a, count F B b] at hun
  omega

theorem dual_eq_neither_add_two (F : Factor V C) (size : Fintype.card V = 16)
    (B : Finset V) (hb : B.card = 6) (a b : C)
    (ha : Inside F a B = 0) (hd : Inside F b B = 0) :
    (partners F B a ∩ partners F B b).card =
    (Bᶜ \ (partners F B a ∪ partners F B b)).card + 2 := by
  have h := common_partners F B a b
  rw [card_compl,size,hb,ha,hd] at h
  omega

/-- Splitting the dual partners into those touched by a repeated color and
those avoiding both gives the exact witness count used by the K16 search. -/
theorem split_duals (F : Factor V C) (size : Fintype.card V = 16)
    (B : Finset V) (hb : B.card = 6) (a b r s : C)
    (ha : Inside F a B = 0) (hd : Inside F b B = 0) :
    let D := partners F B a ∩ partners F B b
    let R := partners F B r ∪ partners F B s
    (D ∩ R).card + (D \ R).card = (Bᶜ \ (partners F B a ∪ partners F B b)).card + 2 := by
  let D := partners F B a ∩ partners F B b
  let R := partners F B r ∪ partners F B s
  have h := card_sdiff_add_card_inter D R
  have q := dual_eq_neither_add_two F size B hb a b ha hd
  change D.card = _ at q
  change (D ∩ R).card + (D \ R).card = _
  omega

omit [Fintype V] in
/-- If no further good dual partner is allowed, the remaining demand for
the two absent colors is bounded by the remaining number of vertices plus
the number that can receive either repeated color. -/
theorem remaining_demand (U A B R S : Finset V)
    (covered : ((U ∩ A) ∩ (U ∩ B)) ⊆ ((U ∩ R) ∪ (U ∩ S))) :
    (U ∩ A).card + (U ∩ B).card ≤ U.card + (U ∩ R).card + (U ∩ S).card := by
  have h₁ := card_union_add_card_inter (U ∩ A) (U ∩ B)
  have h₂ := card_le_card (union_subset (inter_subset_left : U ∩ A ⊆ U)
    (inter_subset_left : U ∩ B ⊆ U))
  have h₃ := card_le_card covered
  have h₄ := card_union_le (U ∩ R) (U ∩ S)
  omega

omit [Fintype V] in
/-- A base with two missing and two doubled colors leaves at least two
good partners per missing color. A point touched by both doubled colors
increases the guaranteed number of good partners by one. -/
theorem good_partners (F : Factor V C) (B : Finset V) (hb : B.card = 6) (a r s : C)
    (ha : Inside F a B = 0) (hr : Inside F r B = 2) (hs : Inside F s B = 2) :
    2 + (partners F B r ∩ partners F B s).card ≤
      (partners F B a \ (partners F B r ∪ partners F B s)).card := by
  have un := card_union_add_card_inter (partners F B r) (partners F B s)
  have dif := card_sdiff_add_card_inter (partners F B a) (partners F B r ∪ partners F B s)
  have le := card_le_card (inter_subset_right :
    partners F B a ∩ (partners F B r ∪ partners F B s) ⊆ partners F B r ∪ partners F B s)
  rw [count F B r,count F B s,hb,hr,hs] at un
  rw [count F B a,hb,ha] at dif
  omega

#print axioms dual_eq_neither_add_two
#print axioms remaining_demand
#print axioms split_duals
#print axioms good_partners
end WildPartners
