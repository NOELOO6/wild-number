import SwapExamples

namespace WildExact.Regroup.OrdinaryTrap
open EdgeWalk WildDeletion
set_option maxRecDepth 10000

private def rows := (((include_str "ordinary-cut-k15.txt").trim.splitOn "\n").map fun line =>
  ((line.splitOn " ").filter (· != "")).map String.toNat!).toArray
private def paint (x y : Fin 15) := Fin.ofNat' 15 (rows.findIdx (fun r => r[x.val]?==some y.val))
def coloring : Coloring 15 15 where
  paint := paint
  symm := by native_decide
  proper := by native_decide

def start := [[0,1,2],[3,4,5],[6,7,8],[9,10,11],[12,13,14]]
def finish := [[1,2,6],[3,4,5],[7,8,12],[9,10,11],[0,13,14]]

theorem two_swaps : swapRecord coloring start 0 0 6 0 12 :=
  record_of_tests _ _ _ _ _ _ _ (by native_decide) (by native_decide) (by native_decide)

private def es := layoutEdges coloring start 0
private theorem seen : ∀ v : Fin 15, if v<6 then (run es 15 1).testBit v.val=true
    else (run es 15 (2^6)).testBit v.val=true := by native_decide
private theorem inside : es.all (fun e => decide (e.1<6 ↔ e.2<6))=true := by native_decide

/-- The only failed color separates the first two triples from the last three. -/
theorem components (a b : Fin 15) : Walk (Adj es) a b ↔ (a<6 ↔ b<6) := by
  have sym : ∀ {x y},Adj es x y → Adj es y x := fun h => h.symm
  constructor
  · intro walk
    induction walk with
    | stay => rfl
    | step _ edge ih =>
      apply ih.trans
      rcases edge with e|e
      · exact of_decide_eq_true (List.all_eq_true.mp inside _ e)
      · exact (of_decide_eq_true (List.all_eq_true.mp inside _ e)).symm
  · intro same
    by_cases ha : a<6
    · have obs (v : Fin 15) (yes : v<6) : Walk (Adj es) 0 v :=
        walk_of_seen 0 v _ (by simpa only [if_pos yes] using seen v)
      exact (backwards sym (obs a ha)).join (obs b (same.mp ha))
    · have obs (v : Fin 15) (no : ¬v<6) : Walk (Adj es) 6 v :=
        walk_of_seen 6 v _ (by simpa only [if_neg no] using seen v)
      exact (backwards sym (obs a ha)).join (obs b (fun h => ha (same.mpr h)))

private def crosses := (List.finRange 15).flatMap fun x =>
  ((List.finRange 15).filter (fun y => x<6 && 6≤y)).map (x,·)
private def failures (p : Fin 15 × Fin 15) := (List.finRange 15).filter fun c =>
  loses (layoutEdges coloring (swapPoints p.1 p.2 start) c)

theorem cross_counts : crosses.length=54 ∧
    (crosses.filter (fun p => !(failures p).contains 0)).length=44 ∧
    ([1,2,3].map (fun k => (crosses.filter (fun p => (failures p).length==k)).length))=[40,12,2] := by
  native_decide

theorem example_exact : Exact coloring 10 := by
  let w : Lines 15 := (chains finish).toFinset
  have legal : Legal w := by unfold Legal; native_decide
  have size : w.card=10 := by native_decide
  exact ⟨⟨w,legal,size,works_of_layout coloring finish (by native_decide)⟩,fun _ h p => odd_lower (by decide) coloring h p⟩

#print axioms components
#print axioms two_swaps
#print axioms cross_counts
#print axioms example_exact
end WildExact.Regroup.OrdinaryTrap
