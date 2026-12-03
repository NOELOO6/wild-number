import SixBlocks

namespace WildSixBlocks
open Finset WildSieve WildExact WildDeletion

/-- Indices of the three triples still to be chosen after the starting seven. -/
def exterior : Finset (Fin 5) := {2,3,4}

private theorem third (i j : Fin 5) (hi : i ∈ exterior) (hj : j ∈ exterior) (ne : i ≠ j) :
    ∃ k ∈ exterior, k ≠ i ∧ k ≠ j ∧ ∀ t ∈ exterior, t=i ∨ t=j ∨ t=k := by
  exact (by decide : ∀ a b : Fin 5, a ∈ exterior → b ∈ exterior → a ≠ b →
    ∃ c ∈ exterior, c ≠ a ∧ c ≠ b ∧ ∀ t ∈ exterior, t=a ∨ t=b ∨ t=c) i j hi hj ne

/-- If the fixed cuts are open and each exterior triple passes the four
endgame tests, all fifteen cuts of the finished layout are open.
The complement of an exterior triple within the nine is the union of the
other two triples. -/
theorem cuts_of_unblocked {V C : Type} [LinearOrder V] (f : C → V → V)
    (r : V) (T : Fin 5 → Finset V) (apart : Pairwise fun i j => Disjoint (T i) (T j))
    (fixedRoot : ∀ c i, i ∉ exterior → ¬ Closed (f c) (insert r (T i)))
    (fixedPair : ∀ c i j, i ∉ exterior → j ∉ exterior → i≠j → ¬ Closed (f c) (T i ∪ T j))
    (unblocked : ∀ c k, k ∈ exterior →
      (¬ Closed (f c) (insert r (T k))) ∧
      (¬ Closed (f c) (exterior.biUnion T \ T k)) ∧
      (∀ a, a ∉ exterior → ¬ Closed (f c) (T a ∪ T k))) :
    (∀ c i, ¬ Closed (f c) (insert r (T i))) ∧
    (∀ c i j, i≠j → ¬ Closed (f c) (T i ∪ T j)) := by
  constructor
  · intro c i
    by_cases hi : i ∈ exterior
    · exact (unblocked c i hi).1
    · exact fixedRoot c i hi
  intro c i j ne
  by_cases hi : i ∈ exterior
  · by_cases hj : j ∈ exterior
    · obtain ⟨k,hk,ki,kj,cover⟩ := third i j hi hj ne
      have eq : exterior.biUnion T \ T k = T i ∪ T j := by
        ext x
        constructor
        · intro h
          obtain ⟨inU,nk⟩ := mem_sdiff.mp h
          obtain ⟨t,ht,xt⟩ := mem_biUnion.mp inU
          rcases cover t ht with rfl|rfl|rfl
          · exact mem_union_left _ xt
          · exact mem_union_right _ xt
          · exact (nk xt).elim
        · intro h
          rcases mem_union.mp h with xi|xj
          · exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,xi⟩, disjoint_left.mp (apart ki.symm) xi⟩
          · exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hj,xj⟩, disjoint_left.mp (apart kj.symm) xj⟩
      rw [← eq]
      exact (unblocked c k hk).2.1
    · rw [union_comm]
      exact (unblocked c i hi).2.2 j hj
  · by_cases hj : j ∈ exterior
    · exact (unblocked c j hj).2.2 i hi
    · exact fixedPair c i j hi hj ne

/-- The certificate supplied by the seven-point endgame. Color counts
on the starting seven also rule out the cut between its two fixed triples. -/
structure OpenEndgame {V C : Type} [LinearOrder V] [Fintype V] (F : Factor V C) (r : V) where
  T : Fin 5 → Finset V
  size : ∀ i, (T i).card=3
  apart : Pairwise fun i j => Disjoint (T i) (T j)
  cover : univ.biUnion T = univ.erase r
  seven : Finset V
  fixed : ∀ i, i ∉ exterior → T i ⊆ seven
  cap : ∀ c, Inside F c seven ≤ 2
  rootCuts : ∀ c i, i ∉ exterior → ¬ Closed (F.f c) (insert r (T i))
  unblocked : ∀ c k, k ∈ exterior →
    (¬ Closed (F.f c) (insert r (T k))) ∧ (¬ Closed (F.f c) (exterior.biUnion T \ T k)) ∧
    (∀ a, a ∉ exterior → ¬ Closed (F.f c) (T a ∪ T k))

theorem OpenEndgame.cuts {V C : Type} [LinearOrder V] [Fintype V]
    {F : Factor V C} {r : V} (L : OpenEndgame F r) :
    (∀ c i, ¬ Closed (F.f c) (insert r (L.T i))) ∧
    (∀ c i j, i ≠ j → ¬ Closed (F.f c) (L.T i ∪ L.T j)) := by
  apply cuts_of_unblocked (F.f) r L.T L.apart L.rootCuts _ L.unblocked
  intro c i j hi hj ne cl
  have six := card_union_of_disjoint (L.apart ne)
  rw [L.size,L.size] at six
  have m := (inside_mono F c (union_subset (L.fixed i hi) (L.fixed j hj))).trans (L.cap c)
  have paired := closed_size (F.invol c) (F.moving c) cl
  unfold Inside at m
  omega

local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq

theorem exact_sixteen_of_endgame (g : Coloring 16 15) (r : Fin 16)
    (L : OpenEndgame (coloringFactor g) r) : Exact g 10 :=
  exact_five_triples g r L.T L.size L.apart L.cover L.cuts.1 L.cuts.2

#print axioms exact_sixteen_of_endgame
#print axioms cuts_of_unblocked
end WildSixBlocks
