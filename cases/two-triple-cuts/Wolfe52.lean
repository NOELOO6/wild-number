import DrawingCheck

namespace WildSieve.Wolfe52
open WildExact WildDeletion EdgeWalk WildCuts.OneExtra.CoreTest

abbrev V := Fin 52
abbrev C := Fin 51

/-- Wolfe's even starter on Z/50, in the coordinates printed by Li and Shu. -/
private def starter : List (Nat × Nat) :=
  [(2,29),(3,35),(4,16),(5,33),(6,43),(7,15),(8,19),(9,30),
   (10,41),(11,46),(12,17),(13,20),(14,28),(18,38),(21,27),(22,23),
   (24,48),(25,34),(26,36),(31,47),(32,49),(37,39),(40,44),(42,45)]

/-- Store the starting endpoint of each oriented starter difference. -/
private def offsets : Array Nat := starter.foldl (fun table (a,b) =>
  (table.set! ((b+50-a)%50) a).set! ((a+50-b)%50) b) (Array.replicate 50 0)

def paint (x y : V) : C :=
  let a := min x.val y.val
  let b := max x.val y.val
  let k := if a = b then 0 else if a = 50 then 50
    else if b = 51 then (a+49)%50 else if b = 50 then a
    else if b-a = 25 then 50 else (a+50-offsets[b-a]!)%50
  Fin.ofNat' 51 k

def wolfe : Coloring 52 51 where
  paint := paint
  symm := by native_decide
  proper := by native_decide

/-- Every pair of these perfect matchings has connected union. -/
theorem perfect (c d : C) (hd : c < d) (x y : V) :
    Walk (Adj (colored wolfe c ++ colored wolfe d)) x y := by
  have h : ∀ i j : C, i < j → passes 0 (colored wolfe i ++ colored wolfe j) = true := by
    native_decide
  exact connected_of_passes _ _ (h c d hd) x y

private def renamed (r : V) : Coloring 52 51 where
  paint x y := paint ((Equiv.swap r 51) x) ((Equiv.swap r 51) y)
  symm _ _ := wolfe.symm _ _
  proper _ _ _ hxy hxz h := (Equiv.swap r 51).injective (wolfe.proper _ _ _
    ((Equiv.swap r 51).injective.ne hxy) ((Equiv.swap r 51).injective.ne hxz) h)

/-- Label the deleted vertex last, then discard it. -/
def deletion (r : V) := restrict (renamed r)

private def base (r : V) : List (Nat × Nat × Nat) :=
  if r.val < 50 then
    [(1,15,45),(2,41,46),(3,44,48),(4,14,50),(5,6,27),(7,31,40),(8,26,43),
     (9,11,13),(10,12,35),(16,38,47),(17,19,49),(18,21,33),(20,32,36),
     (22,23,39),(24,25,28),(29,30,51),(34,37,42)]
  else if r.val = 50 then
    [(0,36,44),(1,4,33),(2,3,42),(5,11,26),(6,21,28),(7,27,49),(8,38,46),
     (9,15,48),(10,23,29),(12,19,22),(13,35,40),(14,24,43),(16,47,51),
     (17,31,37),(18,25,39),(20,30,32),(34,41,45)]
  else
    [(0,32,38),(1,17,29),(2,25,34),(3,9,39),(4,19,27),(5,12,18),(6,23,31),
     (7,10,42),(8,13,43),(11,14,41),(15,35,49),(16,21,36),(20,33,48),
     (22,37,50),(24,30,40),(26,28,47),(44,45,46)]

private def label (r : V) (x : Nat) : C :=
  let y := if x < 50 && r.val < 50 then (x+r.val)%50 else x
  Fin.ofNat' 51 (if y=51 then r.val else y)

def drawing (r : V) : List (Edge 51) := (base r).flatMap fun (a,b,c) =>
  let x := label r a
  [b,c].map fun v => (min x (label r v), max x (label r v))

theorem exact_deletion (r : V) : Exact (deletion r) 34 := by
  have legal : ∀ z : V, ∀ e ∈ (drawing z).toFinset, e.1 < e.2 := by native_decide
  have cost : ∀ z : V, (drawing z).toFinset.card ≤ 34 := by native_decide
  have ok : ∀ (z : V) (c : C), passes 0 (drawing z ++ colored (deletion z) c) = true := by
    native_decide
  exact winner (deletion r) (by decide) (drawing r) (legal r) (cost r) (ok r)

theorem exact_completion : Exact wolfe 34 := by
  apply exact_of_upper _ (fun _ => even_lower (by decide) wolfe)
  apply upper_from_deletion
  have h : renamed 51 = wolfe := by simp [renamed, wolfe]
  obtain ⟨w, legal, size, paths⟩ := (exact_deletion 51).1
  exact ⟨w, legal, size.le, by simpa only [deletion,h] using paths⟩

#print axioms perfect
#print axioms exact_deletion
#print axioms exact_completion
end WildSieve.Wolfe52
