import Teams

namespace WildOrderThree
open Teams

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ring (r : Nat) := 7 <<< (3*r)
def rows := List.range 5
def transversal (a b c d e i : Nat) :=
  bit (3*a+i) ||| bit (3*b+(i+d)%3) ||| bit (3*c+(i+e)%3)
def layouts : List Grouping :=
  rows.map ring :: (rows.flatMap fun a => rows.flatMap fun b => rows.flatMap fun c =>
    if a<b && b<c then (List.range 3).flatMap fun d => (List.range 3).map fun e =>
      (List.range 3).map (transversal a b c d e) ++
      (rows.filter (fun v => v != a && v != b && v != c)).map ring
    else [])
def rotate (v : Nat) := if v==15 then v else 3*(v/3)+(v+1)%3
def mapMask (f : Nat → Nat) (s : Nat) :=
  ((List.range 16).filter s.testBit).foldl (fun z v => z ||| bit (f v)) 0
def validLayout (l : Grouping) :=
  l.length==5 && l.all (fun s => s<32768 && ((List.range 15).filter s.testBit).length==3)
    && l.foldl (· ||| ·) 0 == 32767 && l.all (fun s => l.contains (mapMask rotate s))

theorem invariant_layouts : layouts.length=91 ∧ layouts.Nodup ∧ layouts.all validLayout=true := by
  native_decide

def cutTable : Array Nat := Id.run do
  let mut a := Array.replicate 65536 0
  for (l,i) in layouts.zipIdx do
    for s in unorderedPairs (bit 15::l) (· ||| ·) do
      a := a.modify s (· ||| bit i)
  return a

def lose (table : Array Nat) (m : Matching) :=
  (closedSides m).foldl (fun n s => n ||| table[s]!) 0

def edgeOrbit (a b : Nat) : Nat :=
  let i:=a/3
  let j:=b/3
  if b==15 then 35+i else if i==j then i else 5+3*(j*(j-1)/2+i)+(b%3+3-a%3)%3

def orbitTable : Array Nat := Id.run do
  let mut t := Array.replicate 65536 0
  for a in List.range 15 do
    for b in List.range' (a+1) (15-a) do
      t := t.set! (pair a b) (bit (edgeOrbit a b))
  return t

def distinctOrbits (table : Array Nat) (m : Matching) :=
  (m.foldl (fun (s : Nat × Bool) e =>
    let orbit:=table[e]!
    (s.1 ||| orbit,s.2 && (s.1 &&& orbit)==0)) (0,true)).2


def heavyMatching (table : Array Nat) (m : Matching) :=
  decide (((List.range 91).filter (lose table m).testBit).length ≥ 19)

def eligible : List Matching :=
  let tab := orbitTable
  ((matchings 7 (List.range' 1 14)).map (pair 0 15 :: ·)).filter (distinctOrbits tab)

def heavyMatches : List Matching :=
  let tab := cutTable
  eligible.filter (heavyMatching tab)

theorem starter_counts : eligible.length=83538 ∧ heavyMatches.length=9342 := by native_decide

#print axioms invariant_layouts
#print axioms starter_counts
end WildOrderThree
