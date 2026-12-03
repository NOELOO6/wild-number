import Lean

/-! Rotations on ariavitt's five rooted K15 examples.
    Source tables and provenance are specified in README.md. -/
namespace RootRotation

abbrev Edges := List Nat
abbrev Layout := List (List Nat)

def mask (t : List Nat) : Nat := (t.map (fun v => 2^v)).sum

def cuts : List Nat → List Nat
  | [] => []
  | a :: r => a :: (r.map (a + ·) ++ cuts r)

def crosses (edge cut : Nat) : Bool :=
  let x := edge &&& cut
  x != 0 && x != edge

def wins (cols : List Edges) (t : Layout) : Bool :=
  (cuts (t.map mask)).all (fun cut => cols.all (fun m => m.any (crosses · cut)))

def moved (t : Layout) (a b c : Nat) : Layout :=
  t.map (fun g => g.map (fun x =>
    if x == a then c else if x == b then a else if x == c then b else x))

def count (cols : List Edges) (t : Layout) (a : Nat) : Nat :=
  let out := t.drop 1
  (out.flatMap fun u => out.flatMap fun v =>
    if u == v then [] else u.flatMap fun b => v.map fun c =>
      if wins cols (moved t a b c) then 1 else 0).sum

def counts (cols : List Edges) (t : Layout) : List Nat :=
  (t.headD []).map (count cols t)

def noSwap (cols : List Edges) (t : Layout) : Bool :=
  (List.range 15).all fun a => (List.range a).all fun b =>
    !(wins cols (moved t a b b))

end RootRotation
