import ThreePartialColorings

namespace WildPartialCuts.Examples
open WildExact

/-- One row per smaller endpoint, with the strictly larger endpoints in
increasing order. The diagonal never enters the coloring conditions. -/
private def readColor (rows : Array (Array C)) (x y : V) : C :=
  if x = y then 0 else rows[min x.val y.val]![max x.val y.val - min x.val y.val - 1]!

private theorem realizes (G : Coloring 16 15) (K : K15Data)
    (ok : K.all (fun e => decide (e.1 ≠ e.2.1 ∧ G.paint e.1 e.2.1 = e.2.2)) = true) :
    fitsPaint (restrict G) K := by
  intro e he
  obtain ⟨ne,eq⟩ := of_decide_eq_true (List.all_eq_true.mp ok e he)
  exact (augment_restrict_edge (by decide) G e.1 e.2.1 ne).trans eq

private def rows1 : Array (Array C) :=
  #[#[5,6,7,8,1,2,3,4,13,10,14,11,9,12,0],
    #[9,10,11,0,3,2,6,14,12,8,13,4,7,1],
    #[12,13,3,0,1,7,11,8,4,14,10,5,2],
    #[14,2,13,0,1,8,6,11,4,5,9,3],
    #[6,1,10,9,12,5,2,7,3,0,4],
    #[14,12,13,7,4,10,9,8,11,5],
    #[5,10,4,9,7,12,11,8,6],
    #[11,6,14,9,8,13,4,7],
    #[0,2,5,3,12,14,8],
    #[1,3,5,2,10,9],
    #[13,0,7,3,11],
    #[1,0,6,12],
    #[6,2,10],
    #[1,14],
    #[13]]

private def completion1 : Coloring 16 15 where
  paint := readColor rows1
  symm := by native_decide
  proper := by native_decide

theorem pattern1_realized : ∃ g : Coloring 15 15, fitsPaint g pattern1 :=
  ⟨restrict completion1, realizes completion1 pattern1 (by native_decide)⟩

private def rows2 : Array (Array C) :=
  #[#[5,6,7,8,1,2,12,11,4,3,14,13,9,10,0],
    #[9,10,11,0,4,7,12,13,8,6,14,2,3,1],
    #[12,13,3,14,4,7,5,10,1,0,11,8,2],
    #[14,4,5,13,2,0,1,9,6,8,11,3],
    #[2,10,6,1,7,0,3,5,12,9,4],
    #[11,10,6,8,14,13,9,7,12,5],
    #[0,3,1,9,12,8,13,7,6],
    #[9,3,2,11,1,5,14,8],
    #[14,13,8,4,0,5,10],
    #[11,2,12,10,6,9],
    #[5,7,6,4,12],
    #[10,4,0,7],
    #[3,2,11],
    #[1,14],
    #[13]]

private def completion2 : Coloring 16 15 where
  paint := readColor rows2
  symm := by native_decide
  proper := by native_decide

theorem pattern2_realized : ∃ g : Coloring 15 15, fitsPaint g pattern2 :=
  ⟨restrict completion2, realizes completion2 pattern2 (by native_decide)⟩

private def rows3 : Array (Array C) :=
  #[#[5,6,7,8,1,2,3,10,12,11,4,14,13,9,0],
    #[9,10,11,0,3,2,4,6,14,12,8,7,13,1],
    #[12,13,3,0,5,7,14,8,11,4,10,1,2],
    #[14,2,13,9,0,4,6,8,5,1,11,3],
    #[6,1,10,12,9,7,2,3,5,0,4],
    #[9,8,14,7,10,13,11,4,12,5],
    #[11,8,10,4,5,12,14,7,6],
    #[6,0,1,14,13,12,4,7],
    #[5,3,1,9,11,2,13],
    #[13,3,1,2,8,11],
    #[0,2,9,5,12],
    #[7,6,10,9],
    #[0,6,10],
    #[3,8],
    #[14]]

private def completion3 : Coloring 16 15 where
  paint := readColor rows3
  symm := by native_decide
  proper := by native_decide

theorem pattern3_realized : ∃ g : Coloring 15 15, fitsPaint g pattern3 :=
  ⟨restrict completion3, realizes completion3 pattern3 (by native_decide)⟩

end WildPartialCuts.Examples
