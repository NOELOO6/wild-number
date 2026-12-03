import DrawingCheck

namespace WildSieve.TwoBlockTrap
open Finset WildExact WildDeletion EdgeWalk WildCuts.OneExtra.CoreTest
abbrev V := Fin 51

/-- One upper-triangular row per vertex. The last row is empty. -/
private def rows : Array (Array Nat) := #[
  #[5,4,50,28,2,7,8,1,49,24,42,12,38,21,46,30,9,17,6,15,33,22,20,31,45,3,16,35,26,43,41,27,37,32,14,25,44,40,10,19,34,29,23,47,11,39,48,13,36,18,0],
  #[0,32,2,25,8,6,7,14,9,21,31,41,40,47,17,12,19,15,13,26,4,27,36,42,45,20,37,49,30,24,10,3,35,16,29,39,18,34,50,48,11,22,28,46,43,38,23,33,44,1],
  #[1,5,3,50,30,6,36,42,13,17,48,34,22,39,11,29,24,19,45,15,18,9,8,44,38,47,16,21,32,14,40,12,10,37,25,27,7,26,43,20,49,35,33,31,41,46,23,28,2],
  #[0,33,9,46,35,31,40,5,2,19,20,45,18,44,39,4,41,28,6,15,8,43,23,12,10,37,14,21,11,47,22,29,34,17,13,16,7,38,49,36,26,25,48,30,24,42,27,3],
  #[1,20,9,33,44,8,24,37,10,23,18,6,49,40,13,43,27,25,7,14,12,21,30,36,17,34,31,32,46,29,48,16,15,41,39,3,42,26,38,19,22,50,11,47,45,35,4],
  #[35,42,9,34,21,32,8,27,10,48,24,36,15,16,23,46,7,30,12,19,13,11,41,44,38,4,26,22,45,28,31,18,49,47,0,50,37,43,39,20,17,14,40,29,6,5],
  #[43,0,19,39,48,25,30,29,12,22,47,4,36,1,34,49,24,5,44,41,3,11,31,28,13,45,2,26,40,18,21,46,38,32,23,27,33,16,14,15,17,42,37,10,6],
  #[2,4,31,23,28,40,36,17,3,18,32,45,38,5,16,33,29,14,26,49,19,15,25,48,22,35,10,41,44,34,1,12,11,13,21,27,24,50,20,0,37,47,39,7],
  #[5,45,44,30,3,32,23,10,48,42,11,17,49,27,41,39,40,14,4,15,18,26,16,38,36,37,24,20,13,12,21,29,47,43,25,22,19,46,50,34,28,31,8],
  #[43,27,20,15,1,39,35,28,24,22,37,3,12,45,30,47,25,48,33,0,16,7,17,32,8,38,26,2,23,41,6,9,46,13,40,10,42,29,18,50,21,11],
  #[6,49,14,44,36,25,30,3,37,0,16,47,5,19,18,33,13,12,41,35,38,50,28,34,7,11,22,17,1,23,20,48,4,27,32,29,10,2,46,26,15],
  #[36,16,30,40,15,35,37,33,2,1,14,9,28,4,10,47,49,46,31,43,18,29,50,11,7,41,3,26,38,8,0,12,34,17,22,25,39,20,19,45],
  #[24,7,13,4,34,5,50,22,19,41,44,43,29,9,45,14,6,39,10,35,26,40,23,15,42,16,32,46,18,47,11,0,3,38,1,48,27,33,21],
  #[8,32,13,2,18,0,25,12,42,23,33,50,46,26,45,4,37,9,20,34,36,49,43,29,35,11,17,39,28,47,1,21,6,7,31,44,5,22],
  #[9,47,42,31,19,24,18,13,12,41,22,16,27,4,33,45,25,0,15,48,35,49,28,43,46,14,5,6,50,2,38,3,26,17,11,37,39],
  #[0,27,44,1,5,11,20,3,25,38,49,14,50,2,7,28,41,6,33,43,10,37,29,30,31,26,8,16,21,42,34,4,19,35,15,24],
  #[40,41,28,12,44,31,36,20,37,50,43,26,19,23,14,8,45,38,32,21,16,42,5,27,33,34,7,46,29,9,2,11,48,1,49],
  #[23,7,31,6,46,39,16,10,4,1,25,14,33,0,3,21,17,45,19,43,20,50,24,37,5,32,29,26,13,22,15,8,41,38],
  #[14,45,50,33,43,47,27,22,28,7,25,2,8,36,38,11,20,13,46,6,0,48,16,1,21,12,34,35,49,10,26,9,30],
  #[44,41,18,49,46,23,29,2,48,43,3,42,40,39,25,17,32,26,5,31,35,12,9,20,10,8,21,27,38,30,47,34],
  #[20,8,46,27,32,34,42,30,28,36,18,29,49,14,50,3,48,39,40,10,11,4,35,6,47,33,9,26,21,7,16],
  #[30,40,4,48,31,0,24,21,22,47,15,23,13,36,38,35,10,2,39,32,17,29,42,7,37,43,14,25,8,9],
  #[26,50,28,24,34,17,40,32,35,43,9,3,39,0,11,36,37,45,10,2,48,44,1,19,21,29,5,38,23],
  #[38,13,28,50,32,11,19,1,37,16,21,2,47,0,14,6,42,22,35,8,25,48,10,34,4,31,29,17],
  #[2,32,17,0,34,10,22,7,24,1,26,48,45,37,23,21,35,15,18,49,6,11,44,3,13,42,40],
  #[0,36,31,20,9,49,16,11,39,21,41,24,26,35,1,17,33,15,7,5,30,6,25,3,34,46],
  #[19,38,12,17,36,48,1,15,37,42,47,30,20,18,27,7,6,11,40,5,8,35,39,2,43],
  #[40,10,8,5,23,33,44,46,24,6,31,25,15,29,18,41,32,35,7,39,21,9,22,37],
  #[8,5,6,34,44,42,18,23,3,9,29,13,21,22,2,20,39,27,46,1,43,16,28],
  #[48,23,5,50,27,9,35,1,32,22,47,24,30,39,38,13,45,42,36,7,3,29],
  #[29,24,18,49,0,50,20,11,13,12,6,42,1,4,41,40,47,27,15,46,44],
  #[33,27,46,34,39,19,15,3,20,45,40,17,50,44,12,37,30,2,11,26],
  #[19,4,47,6,31,21,44,2,46,39,42,9,49,25,13,28,1,30,12],
  #[7,42,30,10,0,48,25,14,12,5,13,43,4,31,8,41,17,20],
  #[6,5,30,24,43,28,2,19,31,23,16,47,20,9,18,0,41],
  #[33,27,4,8,44,3,25,30,5,15,1,19,12,22,13,31],
  #[40,45,27,8,1,14,46,17,9,2,28,22,4,12,36],
  #[50,36,4,7,23,9,8,12,49,5,33,38,14,32],
  #[19,22,44,38,28,48,2,8,33,7,34,25,47],
  #[9,15,24,14,33,4,28,18,49,17,45,42],
  #[49,41,34,37,30,36,40,5,16,43,33],
  #[31,19,30,28,0,36,41,40,4,25],
  #[44,45,36,16,3,32,10,50,13],
  #[3,37,26,24,45,0,40,10],
  #[31,41,15,43,14,36,18],
  #[18,45,0,24,23,27],
  #[23,44,32,24,14],
  #[16,12,32,35],
  #[6,20,50],
  #[49,19],
  #[48],
  #[]]

def paint (u v : Fin 52) : V :=
  let a := min u.val v.val
  let b := max u.val v.val
  Fin.ofNat' 51 (if a=b then 0 else (rows[a]!).getD (b-a-1) 0)

def completion : Coloring 52 51 where
  paint := paint
  symm := by native_decide
  proper := by native_decide

def graph : Coloring 51 51 := restrict completion
private def rootMates : Array V := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 21, 43, 9, 32, 42, 46, 10, 20, 23, 44, 49, 33, 12, 13, 22, 15, 41, 31, 45, 28, 29, 18, 35, 37, 40, 19, 47, 36, 27, 17, 14, 24, 34, 39, 26, 30, 11, 25, 38, 50, 16, 48]
def rootMate (c : V) : V := rootMates[c.val]!

theorem rootMate_correct : ∀ c, paint (Fin.last 51) (rootMate c).castSucc = c :=
  by native_decide

def rooted : Finset (Finset V) :=
  ((List.finRange 51).flatMap fun x => ((List.finRange 51).filter (fun y => decide (x<y))).map
    (fun y => ({x,y,rootMate (graph.paint x y)} : Finset V))).toFinset

theorem distinct_triples : rooted.card = 1261 := by native_decide

def layout : List (List V) := [[0, 1, 2], [3, 4, 5], [6, 7, 8], [15, 23, 13], [49, 40, 37], [36, 21, 20], [42, 29, 27], [22, 16, 46], [17, 38, 24], [14, 32, 34], [47, 30, 48], [31, 50, 26], [9, 28, 41], [33, 12, 43], [39, 11, 44], [45, 19, 35], [25, 10, 18]]

private def tree : List V → List (Edge 51)
  | [] => []
  | x::xs => xs.map fun y => (min x y,max x y)

def drawing (blocks : List (List V)) := blocks.flatMap tree
def swapped (u v : V) :=
  layout.map fun t => t.map fun x => if x=u then v else if x=v then u else x

private def failures (blocks : List (List V)) := ((List.finRange 51).filter
  fun c => !(passes 0 (drawing blocks ++ colored graph c))).map Fin.val

theorem old_failures : failures layout = [0,9] := by native_decide
theorem single_planted : layout.filter (fun t => decide (t.toFinset ∈ rooted)) = [[0,1,2]] :=
  by native_decide

theorem eight_repairs_each : ∀ b : Fin 2, ((List.finRange 9).filter (fun k =>
    let f := failures (swapped (Fin.ofNat' 51 (k.val/3)) (Fin.ofNat' 51 (3+3*b.val+k.val%3)))
    !(f.contains 0 || f.contains 9))).length = 8 := by native_decide

/-- For each of the two blocks opposite the planted triple, every one of the
nine exchanges has a rooted obstruction. The block away from the split may
also disconnect a color. -/
theorem rooted_after_each_exchange : ∀ (u : Fin 3) (v : Fin 6),
    ((swapped (Fin.ofNat' 51 u.val) (Fin.ofNat' 51 (3+v.val))).take 3).any
      (fun t => decide (t.toFinset ∈ rooted)) = true := by native_decide

abbrev Cut := Finset V × V
private def cuts : List Cut := [({0,1,2},0), ({0,1,5},5), ({0,1,8},1), ({0,2,4},4), ({0,2,5},2), ({0,3,4},0), ({0,6,7},7), ({0,6,8},0), ({0,7,8},8), ({1,2,3},1), ({1,2,4},2), ({1,4,5},1), ({1,6,7},6), ({1,6,8},8), ({1,7,8},7), ({2,3,5},3), ({2,4,5},5), ({2,6,8},6), ({2,7,8},2), ({3,4,5,6,7,8},9)]

private theorem valid_cuts : ∀ z ∈ cuts, z.1.Nonempty ∧ (∃ b : V, b ∉ z.1) ∧
    ∀ x y : V, x ≠ y → graph.paint x y = z.2 → (x ∈ z.1 ↔ y ∈ z.1) := by native_decide

private theorem find_cut : ∀ u v : V, ∃ z ∈ cuts, ∀ e ∈ (drawing (swapped u v)).toFinset,
    e.1 ∈ z.1 ↔ e.2 ∈ z.1 := by native_decide

/-- Swapping any two of the 51 vertices fails, including exchanges outside
the two localized six-point windows. -/
theorem no_single_swap (u v : V) : ¬Works graph (drawing (swapped u v)).toFinset := by
  obtain ⟨z,hz,lines⟩ := find_cut u v
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,clr⟩ := valid_cuts z hz
  have stay {x y : V} (p : Walk (Joined graph (drawing (swapped u v)).toFinset z.2) x y) :
      x∈z.1 → y∈z.1 := by
    induction p with
    | stay => exact id
    | step _ edge ih =>
      rcases edge with (e|e)|⟨ne,h⟩
      · exact fun hu => (lines _ e).mp (ih hu)
      · exact fun hu => (lines _ e).mpr (ih hu)
      · exact fun hu => (clr _ _ ne h).mp (ih hu)
  exact fun ok => hb (stay (ok z.2 a b) ha)

private def winner := drawing ([[0,1,3],[2,4,6],[5,7,8]] ++ layout.drop 3)
theorem exact_odd : Exact graph 34 :=
  WildCuts.OneExtra.CoreTest.winner graph (by decide) winner
    (by native_decide) (by native_decide) (by native_decide)

theorem exact_even : Exact completion 34 := by
  apply exact_of_upper _ (fun _ => even_lower (by decide) completion)
  apply upper_from_deletion
  obtain ⟨w,legal,size,works⟩ := exact_odd.1
  exact ⟨w,legal,size.le,works⟩

#print axioms no_single_swap
#print axioms exact_odd
#print axioms exact_even
end WildSieve.TwoBlockTrap
