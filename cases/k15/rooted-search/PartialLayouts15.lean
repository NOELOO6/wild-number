import PartialMatchCuts
import FiveTriples15

namespace WildPartialCuts
open Finset WildExact WildSieve WildSixBlocks

local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq

abbrev V := Fin 16
abbrev C := Fin 15
abbrev K15Data := List (Entry V C)

def fitsPaint (g : Coloring 15 15) (K : K15Data) : Prop :=
  ∀ e ∈ K, (augment (by decide : 15%2=1) g).paint e.1 e.2.1 = e.2.2

private theorem agrees_of_paint (g : Coloring 15 15) (K : K15Data)
    (legal : ∀ e ∈ K, e.1 ≠ e.2.1) (paints : fitsPaint g K) :
    agrees (coloringFactor (augment (by decide) g)) K := by
  let G := augment (by decide : 15%2=1) g
  intro e he
  exact G.proper _ _ _ (mate_spec G e.2.2 e.1).1 (legal e he)
    ((mate_spec G e.2.2 e.1).2.trans (paints e he).symm)

def cutPasses (D : V → Finset V) (S : Finset V) := !(canPair D 8 S && canPair D 8 Sᶜ)

def passes (K : K15Data) (T : Fin 5 → Finset V) : Bool :=
  (List.finRange 15).all fun c =>
    let D := fun a => possibleMates K c a
    (List.finRange 5).all fun i =>
      cutPasses D (insert (Fin.last 15) (T i)) &&
      (List.finRange 5).all fun j => i ≥ j || cutPasses D (T i ∪ T j)

/-- A certificate for a partial edge coloring applies to every proper
completion, constructing ten wild edges from the same five triples. -/
theorem exact_of_partial_layout (K : K15Data) (T : Fin 5 → Finset V)
    (legal : ∀ e ∈ K, e.1 ≠ e.2.1) (size : ∀ i, (T i).card=3)
    (apart : Pairwise fun i j => Disjoint (T i) (T j))
    (cover : univ.biUnion T = univ.erase (Fin.last 15)) (test : passes K T=true)
    (g : Coloring 15 15) (paints : fitsPaint g K) : Exact g 10 := by
  have facts := agrees_of_paint g K legal paints
  have row (c : C) (i : Fin 5) := List.all_eq_true.mp
    (List.all_eq_true.mp test c (by simp)) i (by simp)
  have openCut (c : C) (S : Finset V) (ok : cutPasses (possibleMates K c) S = true) :
      ¬ Closed (mate (augment (by decide) g) c) S := by
    apply open_of_test _ facts c S 8
    simpa only [cutPasses,Bool.not_eq_true'] using ok
  apply exact_fifteen g T size apart cover
  · intro c i
    exact openCut c _ (Bool.and_eq_true_iff.mp (row c i)).1
  · intro c i j ne
    have ltCut (i j : Fin 5) (lt : i<j) : ¬ Closed (mate (augment (by decide) g) c) (T i ∪ T j) := by
      have sub := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (row c i)).2 j (by simp)
      apply openCut
      simpa [not_le.mpr lt] using sub
    rcases lt_or_gt_of_ne ne with a|b
    · exact ltCut i j a
    · rw [union_comm]; exact ltCut j i b

#print axioms exact_of_partial_layout
end WildPartialCuts
