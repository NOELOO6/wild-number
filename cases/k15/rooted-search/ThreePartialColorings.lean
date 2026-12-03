import PartialLayouts15

namespace WildPartialCuts.Examples
open Finset WildExact
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq
set_option maxRecDepth 5000

def pattern1 : K15Data :=
  [(15,1,1),(15,2,2),(15,4,4),(15,5,5),(15,6,6),
   (15,8,8),(15,9,9),(15,10,11),(15,11,12),(0,1,5),
   (0,2,6),(0,3,7),(0,4,8),(0,6,2),(0,7,3),
   (0,8,4),(0,9,13),(0,11,14),(1,3,10),(1,4,11),
   (1,5,0),(1,6,3),(1,7,2),(1,8,6),(1,9,14),
   (1,10,12),(1,11,8),(2,5,3),(2,6,0),(2,7,1),
   (2,8,7),(2,9,11),(2,10,8),(2,11,4),(3,4,14),
   (3,5,2),(3,6,13),(3,7,0),(3,10,6),(3,11,11),
   (4,5,6),(4,6,1),(4,7,10),(4,8,9),(4,9,12),
   (4,10,5),(4,11,2)]

def layout1 (i : Fin 5) : Finset V := match i.val with
  | 0 => {0,2,4}
  | 1 => {1,6,9}
  | 2 => {3,7,8}
  | 3 => {5,10,11}
  | _ => {12,13,14}

private theorem finite1 : passes pattern1 layout1 = true := by native_decide

theorem exact_pattern1 (g : Coloring 15 15) (h : fitsPaint g pattern1) : Exact g 10 :=
  exact_of_partial_layout pattern1 layout1 (fun e he => of_decide_eq_true
    (List.all_eq_true.mp (by decide : pattern1.all (fun x => decide (x.1 ≠ x.2.1)) = true) e he))
    (by decide) (by change ∀ i j : Fin 5, i ≠ j → Disjoint (layout1 i) (layout1 j); decide) (by decide)
    finite1 g h

#print axioms exact_pattern1
def pattern2 : K15Data :=
  [(15,1,1),(15,2,2),(15,3,3),(15,4,4),(15,6,6),
   (15,7,8),(15,8,10),(15,9,9),(15,11,7),(0,2,6),
   (0,5,1),(0,6,2),(0,7,12),(0,8,11),(0,9,4),
   (0,10,3),(0,11,14),(1,2,9),(1,3,10),(1,5,0),
   (1,7,7),(1,8,12),(1,9,13),(1,10,8),(1,11,6),
   (2,3,12),(2,4,13),(2,5,3),(2,6,14),(2,7,4),
   (2,8,7),(2,9,5),(2,10,10),(2,11,1),(3,4,14),
   (3,5,4),(3,6,5),(3,7,13),(3,10,1),(3,11,9),
   (4,5,2),(4,6,10),(4,7,6),(4,8,1),(4,9,7),
   (4,10,0),(4,11,3)]

def layout2 (i : Fin 5) : Finset V := match i.val with
  | 0 => {0,1,7}
  | 1 => {2,5,10}
  | 2 => {3,4,8}
  | 3 => {6,9,11}
  | _ => {12,13,14}

private theorem finite2 : passes pattern2 layout2 = true := by native_decide

theorem exact_pattern2 (g : Coloring 15 15) (h : fitsPaint g pattern2) : Exact g 10 :=
  exact_of_partial_layout pattern2 layout2 (fun e he => of_decide_eq_true
    (List.all_eq_true.mp (by decide : pattern2.all (fun x => decide (x.1 ≠ x.2.1)) = true) e he))
    (by decide) (by change ∀ i j : Fin 5, i ≠ j → Disjoint (layout2 i) (layout2 j); decide) (by decide)
    finite2 g h

#print axioms exact_pattern2
def pattern3 : K15Data :=
  [(15,0,0),(15,1,1),(15,2,2),(15,5,5),(15,6,6),
   (15,7,7),(15,9,11),(15,10,12),(15,11,9),(0,1,5),
   (0,2,6),(0,4,8),(0,5,1),(0,6,2),(0,7,3),
   (0,8,10),(0,9,12),(0,10,11),(0,11,4),(1,3,10),
   (1,5,0),(1,6,3),(1,7,2),(1,8,4),(1,9,6),
   (2,4,13),(2,5,3),(2,6,0),(2,7,5),(2,8,7),
   (2,9,14),(2,10,8),(2,11,11),(3,4,14),(3,5,2),
   (3,6,13),(3,7,9),(3,8,0),(3,9,4),(3,10,6),
   (3,11,8),(4,7,10),(4,8,12),(4,9,9),(4,10,7)]

def layout3 (i : Fin 5) : Finset V := match i.val with
  | 0 => {0,2,10}
  | 1 => {1,5,8}
  | 2 => {3,4,7}
  | 3 => {6,9,11}
  | _ => {12,13,14}

private theorem finite3 : passes pattern3 layout3 = true := by native_decide

theorem exact_pattern3 (g : Coloring 15 15) (h : fitsPaint g pattern3) : Exact g 10 :=
  exact_of_partial_layout pattern3 layout3 (fun e he => of_decide_eq_true
    (List.all_eq_true.mp (by decide : pattern3.all (fun x => decide (x.1 ≠ x.2.1)) = true) e he))
    (by decide) (by change ∀ i j : Fin 5, i ≠ j → Disjoint (layout3 i) (layout3 j); decide) (by decide)
    finite3 g h

#print axioms exact_pattern3
end WildPartialCuts.Examples
