import DrawingCheck

namespace WildSieve.BlockedNine
open Finset WildExact WildDeletion EdgeWalk WildCuts.OneExtra.CoreTest
abbrev V := Fin 51

/-- One upper-triangular row per vertex. The last row is empty. -/
private def rows : Array (Array Nat) := #[
  #[5,6,2,1,32,8,29,3,44,18,12,9,33,11,13,25,10,17,34,7,39,4,38,45,49,42,19,26,15,50,21,20,16,47,36,22,28,31,27,43,37,24,41,48,35,14,23,40,46,30,0],
  #[7,0,2,8,29,21,4,14,44,16,39,9,15,27,10,49,48,17,50,47,30,18,6,32,13,28,12,42,26,45,37,31,46,19,34,23,11,24,41,38,22,25,35,36,40,43,3,20,33,1],
  #[1,0,45,30,8,5,29,12,14,11,15,17,43,18,28,9,47,48,20,37,49,42,38,31,25,46,26,22,19,34,35,4,41,44,40,39,10,21,50,27,3,16,24,23,36,32,33,13,2],
  #[7,6,4,5,32,13,16,41,46,17,34,26,20,38,21,15,19,50,35,9,37,27,36,22,24,14,31,8,33,39,45,28,43,29,40,11,10,48,44,42,47,49,18,12,25,30,23,3],
  #[3,47,6,39,34,29,40,41,20,27,18,12,13,10,8,32,16,31,25,11,24,26,43,48,30,19,50,35,5,15,37,23,17,22,49,42,36,33,45,21,44,9,46,38,28,14,4],
  #[7,4,0,40,14,38,1,11,48,19,35,15,46,28,49,12,9,36,31,30,25,42,29,47,37,33,17,21,23,22,2,44,10,16,24,41,20,39,18,43,34,26,50,13,27,5],
  #[3,2,37,1,39,15,40,9,0,23,35,24,44,25,36,19,42,50,11,32,45,49,12,10,43,48,17,31,21,16,38,27,34,18,5,41,14,13,20,46,22,33,26,28,6],
  #[1,12,22,9,45,18,24,10,11,46,33,41,34,49,23,40,17,42,43,32,37,35,39,26,2,15,28,50,31,16,19,0,20,14,13,27,38,25,30,48,47,36,44,7],
  #[16,23,27,17,42,44,47,13,18,31,22,28,14,50,46,19,15,24,10,41,48,34,30,7,25,40,29,37,26,33,35,12,6,38,11,43,9,21,45,20,49,36,8],
  #[32,45,19,26,46,48,28,9,22,6,11,1,43,17,38,23,39,31,4,36,21,27,49,0,42,24,3,33,25,18,8,47,30,7,10,15,41,5,35,50,2,20],
  #[50,35,47,0,4,5,3,19,42,33,2,15,21,10,41,8,36,17,38,25,48,30,40,34,9,13,43,26,28,46,39,49,31,7,11,27,24,45,6,20,37],
  #[32,28,35,24,48,44,2,25,18,43,1,8,36,37,21,46,19,11,3,4,47,23,6,5,42,10,20,17,26,7,31,0,34,22,13,33,30,29,49,15],
  #[31,47,49,38,6,14,33,3,29,42,5,30,40,0,12,16,21,36,23,8,7,18,26,25,13,50,37,48,20,28,44,27,4,10,2,24,34,22,43],
  #[6,46,8,41,13,14,43,23,25,34,5,29,3,4,30,37,24,44,19,45,27,1,21,48,7,38,39,22,2,32,12,0,16,35,49,10,50,36],
  #[28,7,4,25,31,36,13,38,23,39,20,37,30,2,10,45,3,14,41,5,32,19,22,8,29,33,26,42,12,49,1,50,21,18,43,40,16],
  #[21,20,45,11,41,42,22,2,23,36,40,39,5,25,12,31,50,32,37,16,29,9,30,3,44,35,14,6,17,38,8,1,15,7,34,33],
  #[2,30,45,15,9,40,16,33,22,29,6,47,49,4,0,1,27,26,31,32,46,37,50,36,24,19,17,41,34,42,39,44,3,43,14],
  #[16,30,37,0,34,31,1,8,7,47,27,29,17,36,26,48,25,23,45,50,21,22,32,11,39,5,33,19,24,42,43,14,12,40],
  #[40,12,37,0,44,35,34,47,3,36,5,11,20,18,1,49,6,27,42,43,4,29,15,7,28,26,50,38,32,41,8,39,23],
  #[21,48,32,20,16,10,35,27,50,4,38,46,23,19,7,39,26,24,1,5,3,43,18,2,36,37,0,29,13,12,9,49],
  #[22,45,10,27,39,44,2,38,23,20,47,4,9,16,8,5,0,46,30,31,13,40,24,42,26,6,17,14,1,29,35],
  #[27,15,18,17,5,33,35,24,8,6,32,11,44,40,7,41,38,21,4,46,3,10,25,45,26,34,28,31,19,30],
  #[48,14,16,41,29,7,18,28,13,6,44,24,49,8,39,2,47,5,10,26,36,3,33,12,20,46,11,17,21],
  #[4,43,30,11,6,50,1,7,45,37,14,33,47,12,29,39,13,32,0,26,24,27,3,28,22,19,35,41],
  #[3,48,21,0,13,40,49,9,34,8,46,24,7,47,12,22,2,43,20,28,29,44,15,26,41,32,25],
  #[45,1,33,6,48,35,0,26,50,2,46,31,44,19,47,12,5,13,4,14,28,25,21,18,7,9],
  #[38,11,2,6,10,28,46,19,34,9,14,12,1,49,23,50,22,20,17,33,4,27,15,16,18],
  #[44,8,18,17,24,50,41,20,48,49,9,23,15,40,16,35,5,13,37,14,7,0,26,34],
  #[31,43,32,10,28,21,42,18,45,34,14,25,1,9,40,22,23,20,3,8,39,15,13],
  #[7,40,22,33,39,3,20,34,41,43,9,27,45,1,19,28,32,44,0,16,46,17],
  #[41,29,2,33,13,14,27,5,9,0,44,35,16,30,46,15,49,23,32,42,47],
  #[5,18,1,25,12,37,16,42,34,28,29,15,14,39,22,9,2,24,38,11],
  #[3,36,15,11,25,42,13,38,16,12,46,40,21,43,31,39,44,41,27],
  #[29,4,36,47,14,20,30,42,8,43,6,10,49,13,12,22,24,38],
  #[43,38,20,13,32,17,0,48,30,2,12,35,10,11,9,3,22],
  #[30,11,35,44,14,45,10,18,0,7,48,27,17,38,47,12],
  #[15,28,41,40,49,1,33,50,6,17,0,10,35,4,39],
  #[3,6,35,18,36,21,1,30,2,8,19,4,5,32],
  #[15,45,4,23,49,32,18,36,6,48,17,0,24],
  #[2,33,25,8,46,40,31,7,36,48,45,26],
  #[19,37,50,23,16,7,11,6,27,1,28],
  #[17,9,8,3,29,30,34,25,21,31],
  #[34,15,32,11,47,4,21,6,46],
  #[29,47,4,38,37,23,48,19],
  #[31,39,37,9,45,11,44],
  #[5,41,42,2,8,48],
  #[19,1,47,25,45],
  #[16,40,18,50],
  #[5,31,29],
  #[37,42],
  #[10],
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
def layout : List (List V) := [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16, 17], [23, 29, 50], [33, 43, 46], [36, 28, 20], [31, 41, 37], [35, 48, 18], [38, 34, 47], [22, 25, 19], [21, 40, 26], [42, 44, 32], [49, 24, 30], [45, 39, 27]]

def exterior := layout.drop 3

private def tree : List V → List (Edge 51)
  | [] => []
  | x::xs => xs.map fun y => (min x y,max x y)

def drawing (blocks : List (List V)) := blocks.flatMap tree
private def original := drawing layout
theorem initial_failures : ((List.finRange 51).filter (fun c => !(passes 0 (original ++ colored graph c)))).map Fin.val = [3] := by native_decide

private def opened := drawing ([[0,1,2,3,4,5,6,7,8]] ++ exterior)
theorem coarse_connected : Works graph opened.toFinset := by
  have h : ∀ c, passes 0 (opened ++ colored graph c) = true := by native_decide
  exact fun c x y => to_graph graph opened c (connected_of_passes _ _ (h c) x y)

abbrev Cut := Finset V × V
private def cuts : List Cut := [({0,1,3},0), ({0,1,4},1), ({0,1,5},5), ({0,1,6,12,13,14},9), ({0,1,7,15,16,17},10), ({0,2,3},2), ({0,2,4},0), ({0,2,5,12,13,14},11), ({0,2,6},6), ({0,2,7,9,10,11},12), ({0,3,8},3), ({0,4,8,15,16,17},13), ({0,5,8},0), ({0,6,8},8), ({1,2,3,4,5,6},7), ({1,2,3},1), ({1,2,4},2), ({1,2,5,9,10,11},14), ({1,2,6,12,13,14},15), ({1,2,7},7), ({1,3,8,9,10,11},16), ({1,4,8},4), ({1,5,8},8), ({0,2,3,4,5,7},6), ({1,7,8},1), ({2,3,8,12,13,14},17), ({2,4,8,15,16,17},18), ({2,5,8},5), ({2,6,8},2), ({2,7,8},8), ({3,4,5},3), ({3,4,6},4), ({3,4,7},7), ({3,5,6},6), ({3,5,7},5), ({3,6,7},3), ({0,1,2,3,7,8},5), ({4,5,7},4), ({4,6,7},6), ({5,6,7},7)]
private theorem valid_cuts : ∀ z ∈ cuts, z.1.Nonempty ∧ (∃ b : V, b ∉ z.1) ∧
    ∀ x y : V, x ≠ y → graph.paint x y = z.2 → (x ∈ z.1 ↔ y ∈ z.1) := by native_decide

abbrev Socket := Fin 9
def tripleChoices : Finset (Finset Socket) := (univ : Finset Socket).powersetCard 3

def block (s : Finset Socket) : List V := ((List.finRange 9).filter (fun i => decide (i ∈ s))).map fun i => ⟨i.val, by omega⟩
def groups (a b : Finset Socket) := [block a, block b, block (univ \ (a ∪ b))] ++ exterior

/-- Allow every possible line inside any of the seventeen blocks. -/
def internalLines (a b : Finset Socket) : Finset (Edge 51) :=
  ((groups a b).flatMap fun t => t.flatMap fun x => t.map fun y => (x,y)).toFinset

private def uniform (t : List V) (h : Finset V) : Bool :=
  (t.all fun x => decide (x ∈ h)) || (t.all fun x => decide (x ∉ h))

private theorem separated : ∀ a ∈ tripleChoices, ∀ b ∈ tripleChoices, Disjoint a b →
    ∃ z ∈ cuts, (groups a b).all (fun t => uniform t z.1) = true := by
  native_decide

private theorem full_cut (a b : Finset Socket) (ha : a ∈ tripleChoices)
    (hb : b ∈ tripleChoices) (hd : Disjoint a b) :
    ∃ z ∈ cuts, ∀ e ∈ internalLines a b, e.1 ∈ z.1 ↔ e.2 ∈ z.1 := by
  obtain ⟨z,hz,h⟩ := separated a ha b hb hd
  refine ⟨z,hz,?_⟩
  intro e he
  simp only [internalLines, List.mem_toFinset, List.mem_flatMap, List.mem_map] at he
  obtain ⟨t,ht,x,hx,y,hy,rfl⟩ := he
  have ht' := List.all_eq_true.mp h t ht
  simp only [uniform, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at ht'
  rcases ht' with yes | no
  · exact ⟨fun _ => yes y hy, fun _ => yes x hx⟩
  · exact ⟨fun hit => (no x hx hit).elim, fun hit => (no y hy hit).elim⟩

theorem no_internal_lines (a b : Finset Socket) (ha : a ∈ tripleChoices)
    (hb : b ∈ tripleChoices) (hd : Disjoint a b) (w : Finset (Edge 51))
    (hw : w ⊆ internalLines a b) : ¬Works graph w := by
  obtain ⟨z,hz,lines⟩ := full_cut a b ha hb hd
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,clr⟩ := valid_cuts z hz
  have stay {x y : V} (p : Walk (Joined graph w z.2) x y) :
      x ∈ z.1 → y ∈ z.1 := by
    induction p with
    | stay => exact id
    | step _ edge ih =>
      rcases edge with (e|e)|⟨ne,h⟩
      · exact fun h' => (lines _ (hw e)).mp (ih h')
      · exact fun h' => (lines _ (hw e)).mpr (ih h')
      · exact fun h' => (clr _ _ ne h).mp (ih h')
  exact fun ok => hv (stay (ok z.2 u v) hu)

private def winner := drawing (layout.map fun t =>
  t.map fun x => if x = 3 then 9 else if x = 9 then 3 else x)

theorem exact_odd : Exact graph 34 :=
  WildCuts.OneExtra.CoreTest.winner graph (by decide) winner
    (by native_decide) (by native_decide) (by native_decide)

theorem exact_even : Exact completion 34 := by
  apply exact_of_upper _ (fun _ => even_lower (by decide) completion)
  apply upper_from_deletion
  obtain ⟨w,legal,size,works⟩ := exact_odd.1
  exact ⟨w,legal,size.le,works⟩

#print axioms no_internal_lines
#print axioms exact_odd
#print axioms exact_even
end WildSieve.BlockedNine
