import EndgameCuts
import GraphSieve

namespace WildSixBlocks
open Finset WildExact WildSieve WildDeletion
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq
set_option maxHeartbeats 1200000

/-- For fifteen ordinary vertices, the singleton in the augmented matching
must be the added vertex. A successful layout uses only ordinary wild edges. -/
theorem exact_fifteen (g : Coloring 15 15) (T : Fin 5 → Finset (Fin 16))
    (size : ∀ i, (T i).card = 3) (apart : Pairwise fun i j => Disjoint (T i) (T j))
    (cover : univ.biUnion T = univ.erase (Fin.last 15))
    (rootCuts : ∀ c i, ¬ Closed (mate (augment (by decide) g) c) (insert (Fin.last 15) (T i)))
    (pairCuts : ∀ c i j, i ≠ j → ¬ Closed (mate (augment (by decide) g) c) (T i ∪ T j)) :
    Exact g 10 := by
  classical
  let r := Fin.last 15
  let B : Fin 6 → Finset (Fin 16) := Fin.cases {r} T
  let G := augment (by decide : 15%2=1) g
  have facts := with_singleton (mate G) r T size apart cover rootCuts pairCuts
  have miss (i) : r ∉ T i := by
    intro h
    have hr : r ∈ univ.biUnion T := mem_biUnion.mpr ⟨i,mem_univ i,h⟩
    rw [cover] at hr
    exact (mem_erase.mp hr).1 rfl
  let w : Lines 15 := univ.biUnion (fun i => spokes (oldPart (T i)))
  have draw (i) : spokes (oldPart (T i)) ⊆ w := fun _ h => mem_biUnion.mpr ⟨i,mem_univ i,h⟩
  apply exact_of_upper _ (fun _ => odd_lower (by decide) g)
  refine ⟨w,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,h⟩ := mem_biUnion.mp he
    exact spokes_legal _ e h
  · calc
      w.card ≤ ∑ i : Fin 5, (spokes (oldPart (T i))).card := card_biUnion_le
      _ ≤ ∑ _i : Fin 5, 2 := sum_le_sum (fun i _ =>
        (spokes_bound _).trans (by rw [old_size _ (miss i),size]))
      _ = 10 := by decide
  intro c x y
  apply Classical.byContradiction
  intro lost
  obtain ⟨S,yes,no,cl,coh⟩ := closed_side_of_failure g (by decide) w c x y lost
  apply pair_obstruction (mate G c) (mate_involutive G c) (fun v => (mate_spec G c v).1)
    B facts.1 facts.2.1 facts.2.2.1 (facts.2.2.2 c) S yes no cl
  intro i
  cases i using Fin.cases with
  | zero =>
    change {r} ⊆ S ∨ Disjoint {r} S
    by_cases h : r ∈ S
    · exact .inl (singleton_subset_iff.mpr h)
    · exact .inr (disjoint_singleton_left.mpr h)
  | succ i =>
    change T i ⊆ S ∨ Disjoint (T i) S
    by_cases h : Disjoint (T i) S
    · exact .inr h
    obtain ⟨v,hv,vs⟩ := not_disjoint_iff.mp h
    exact .inl (fun u hu => coh (T i) (miss i) (draw i) v hv u hu vs)

theorem exact_fifteen_of_endgame (g : Coloring 15 15)
    (L : OpenEndgame (coloringFactor (augment (by decide : 15%2=1) g)) (Fin.last 15)) :
    Exact g 10 := exact_fifteen g L.T L.size L.apart L.cover L.cuts.1 L.cuts.2

#print axioms exact_fifteen_of_endgame
#print axioms exact_fifteen
end WildSixBlocks
