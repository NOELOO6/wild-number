import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace WildSieve.ExcludedPairs
open Finset
variable {V : Type*} [DecidableEq V]

def foreign (S : Finset V) (P : Finset (Finset V)) : ℕ :=
  ∑ B∈P, (S \ B).card

private theorem contributes (S : Finset V) {P : Finset (Finset V)} {B : Finset V}
    (hb : B∈P) : (S \ B).card ≤ foreign S P := by
  classical
  exact single_le_sum (fun A _ => Nat.zero_le (S \ A).card) hb

/-- A covered far side either uses only singly excluded blocks, is one
    excluded pair, or leaves a counted interaction of distinct sources. -/
theorem far_side (S F : Finset V) (P : Finset (Finset V))
    (pairs : ∀ B∈P, B.card=2) (large : 2≤F.card)
    (cover : F⊆S ∪ P.biUnion id) :
    F⊆S ∨ F∈P ∨ 0<foreign S P ∨ 2≤P.card := by
  classical
  by_cases many : 2≤P.card
  · exact Or.inr (Or.inr (Or.inr many))
  by_cases empty : P=∅
  · left; simpa [empty] using cover
  obtain ⟨B,rfl⟩ := card_eq_one.mp (show P.card=1 from
    le_antisymm (by omega) (card_pos.mpr (nonempty_iff_ne_empty.mpr empty)))
  have two := pairs B (mem_singleton_self _)
  simp only [singleton_biUnion, id_eq] at cover
  by_cases sub : S⊆B
  · have fb : F⊆B := cover.trans (union_subset sub (Subset.rfl))
    have eq := eq_of_subset_of_card_le fb (two ▸ large)
    exact Or.inr (Or.inl (mem_singleton.mpr eq))
  · obtain ⟨x,hx,xb⟩ := not_subset.mp sub
    have pos : 0<(S \ B).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,xb⟩⟩
    exact Or.inr (Or.inr (Or.inl (pos.trans_le (contributes S (mem_singleton_self B)))))

/-- A fully covered set of at least five blocks with at least one
    two-block exclusion supplies two units of interference. -/
theorem entire (U S : Finset V) (P : Finset (Finset V)) (pairs : ∀ B∈P,B.card=2)
    (large : 5≤U.card) (nonempty : P.Nonempty) (cover : U⊆S ∪ P.biUnion id) :
    2≤foreign S P + P.card.choose 2 := by
  classical
  by_cases many : 3≤P.card
  · have h := Nat.choose_le_choose 2 many
    have v : (3:Nat).choose 2=3 := by decide
    omega
  by_cases one : P.card=1
  · obtain ⟨B,rfl⟩ := card_eq_one.mp one
    have two := pairs B (mem_singleton_self _)
    simp only [singleton_biUnion,id_eq] at cover
    have sub : U⊆(S \ B)∪B := by simpa only [sdiff_union_self_eq_union] using cover
    have a := (card_le_card sub).trans (card_union_le _ _)
    have b := contributes S (mem_singleton_self B)
    omega
  · have sz : P.card=2 := by have := card_pos.mpr nonempty; omega
    obtain ⟨A,B,ab,rfl⟩ := card_eq_two.mp sz
    have ac := pairs A (mem_insert_self _ _)
    have bc := pairs B (mem_insert_of_mem (mem_singleton_self _))
    have h : ¬ U⊆A ∪ B := by
      intro sub
      have := (card_le_card sub).trans (card_union_le A B)
      omega
    obtain ⟨v,hv,out⟩ := not_subset.mp h
    have hs : v∈S := by
      have := cover hv
      simpa only [biUnion_insert, singleton_biUnion, id_eq, mem_union, or_false,
        show v∉A from fun a => out (mem_union_left _ a),
        show v∉B from fun b => out (mem_union_right _ b)] using this
    have a : 0 < (S \ A).card :=
      card_pos.mpr ⟨v,mem_sdiff.mpr ⟨hs,fun ha => out (mem_union_left _ ha)⟩⟩
    have b : 0 < (S \ B).card :=
      card_pos.mpr ⟨v,mem_sdiff.mpr ⟨hs,fun hb => out (mem_union_right _ hb)⟩⟩
    simp only [foreign, sum_insert ((show A∉({B} : Finset (Finset V)) by simpa using ab)), sum_singleton]
    omega

#print axioms far_side
#print axioms entire
end WildSieve.ExcludedPairs
