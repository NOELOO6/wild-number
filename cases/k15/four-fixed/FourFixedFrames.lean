import SixFixedFrames

/-! Four fixed vertices of an involution on a K16 factorization.
Enumerate actual matchings on the twelve moving vertices independently of the
cycle decomposition used to propose the 22 and 40 representatives. -/
namespace WildFourFixedFrames
open WildSixFixedFrames (Row rowMask edgeBit permutations)
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def straight (a b s : Nat) : Row := [(2*a,2*b+s),(2*a+1,2*b+1-s)]

/-- Each ring is either internally matched or attached to a whole other ring. -/
def invariantRows : List Nat → List Row
  | [] => [[]]
  | a::rest =>
    ((invariantRows rest).map ((2*a,2*a+1)::·)) ++ rest.flatMap fun b =>
      ((invariantRows (rest.erase b)).flatMap fun r => [straight a b 0 ++ r, straight a b 1 ++ r])
termination_by l => l.length
decreasing_by all_goals simp_wf; all_goals exact Nat.lt_succ_of_le (List.length_erase_le ..)

def ringEdges := (List.range 6).foldl (fun m r => m ||| edgeBit (2*r) (2*r+1)) 0
def pack3 (a b c : Nat) := Id.run do
  let lo := min a (min b c)
  let hi := max a (max b c)
  let mid := a+b+c-lo-hi
  return lo ||| (mid <<< 66) ||| (hi <<< 132)

def allFrames : Std.HashSet Nat := Id.run do
  let rows := ((invariantRows (List.range 6)).map rowMask).toArray
  let mut bucket : Std.HashMap Nat (Array Nat) := {}
  for m in rows do
    let key := ringEdges &&& m
    bucket := bucket.insert key ((bucket.getD key #[]).push m)
  let mut found := {}
  for i in [:rows.size] do
    let a := rows[i]!
    for j in [i+1:rows.size] do
      let b := rows[j]!
      if a &&& b == 0 then
        let ab := a ||| b
        for c in bucket.getD (ringEdges ^^^ (ringEdges &&& ab)) #[] do
          if ab &&& c == 0 then found := found.insert (pack3 a b c)
  return found

/-- Each cycle starts at its distinguished vertex when the deletion moves.
The closing edge carries the cycle parity after choices of ring origins. -/
abbrev Component := List Nat × Nat
abbrev Picture := List Component

def palette (pic : Picture) : Array Row := Id.run do
  let mut colors : Array Row := #[[],[],[]]
  let mut start := 0
  for (w, parity) in pic do
    for i in [:w.length] do
      let a := start+i
      let b := start+(i+1)%w.length
      let c := w[i]!
      let last := w[(i+w.length-1)%w.length]!
      let missing := 3-last-c
      colors := colors.modify c (straight a b (if i+1==w.length then parity else 0) ++ ·)
      colors := colors.modify missing ((2*a,2*a+1)::·)
    start := start+w.length
  return colors

def fixed : List Picture := [
  [([0,1],1),([0,1],1),([0,1],1)],
  [([0,1],1),([0,1],1),([0,2],1)],
  [([0,1],1),([0,1,0,1],0)],
  [([0,1],1),([0,1,0,1],1)],
  [([0,1],1),([0,1,0,2],0)],
  [([0,1],1),([0,1,0,2],1)],
  [([0,1],1),([0,2],1),([1,2],1)],
  [([0,1],1),([0,2,0,2],0)],
  [([0,1],1),([0,2,0,2],1)],
  [([0,1],1),([0,2,1,2],0)],
  [([0,1],1),([0,2,1,2],1)],
  [([0,1,0,1,0,1],0)],
  [([0,1,0,1,0,1],1)],
  [([0,1,0,1,0,2],0)],
  [([0,1,0,1,0,2],1)],
  [([0,1,0,2,1,2],0)],
  [([0,1,0,2,1,2],1)],
  [([0,1,2],0),([0,1,2],0)],
  [([0,1,2],0),([0,1,2],1)],
  [([0,1,2],1),([0,1,2],1)],
  [([0,1,2,0,1,2],0)],
  [([0,1,2,0,1,2],1)]]

def moved : List Picture := [
  [([0,1],1),([0,1],1),([0,1],1)],
  [([0,1],1),([0,1],1),([0,2],1)],
  [([0,1],1),([0,1,0,1],0)],
  [([0,1],1),([0,1,0,1],1)],
  [([0,1],1),([0,1,0,2],0)],
  [([0,1],1),([0,1,0,2],1)],
  [([0,1],1),([0,2],1),([0,2],1)],
  [([0,1],1),([0,2],1),([1,2],1)],
  [([0,1],1),([0,2,0,2],0)],
  [([0,1],1),([0,2,0,2],1)],
  [([0,1],1),([0,2,1,2],0)],
  [([0,1],1),([0,2,1,2],1)],
  [([0,1,0,1],0),([0,1],1)],
  [([0,1,0,1],0),([0,2],1)],
  [([0,1,0,1],1),([0,1],1)],
  [([0,1,0,1],1),([0,2],1)],
  [([0,1,0,1,0,1],0)],
  [([0,1,0,1,0,1],1)],
  [([0,1,0,1,0,2],0)],
  [([0,1,0,1,0,2],1)],
  [([0,1,0,1,2,1],0)],
  [([0,1,0,1,2,1],1)],
  [([0,1,0,2],0),([0,1],1)],
  [([0,1,0,2],0),([0,2],1)],
  [([0,1,0,2],0),([1,2],1)],
  [([0,1,0,2],1),([0,1],1)],
  [([0,1,0,2],1),([0,2],1)],
  [([0,1,0,2],1),([1,2],1)],
  [([0,1,0,2,0,1],0)],
  [([0,1,0,2,0,1],1)],
  [([0,1,0,2,1,2],0)],
  [([0,1,0,2,1,2],1)],
  [([0,1,2],0),([0,1,2],0)],
  [([0,1,2],0),([0,1,2],1)],
  [([0,1,2],1),([0,1,2],0)],
  [([0,1,2],1),([0,1,2],1)],
  [([0,1,2,0,1,2],0)],
  [([0,1,2,0,1,2],1)],
  [([0,1,2,0,2,1],0)],
  [([0,1,2,0,2,1],1)]]

def activeRows (reps : List Picture) := ((reps.flatMap fun f => (palette f).toList).eraseDups).toArray

def classify (movedRoot : Bool) : Bool := Id.run do
  let reps := if movedRoot then moved else fixed
  let rows := activeRows reps
  let keys := reps.map fun pic => (palette pic).map fun row => rows.toList.idxOf row
  let mut images : Std.HashSet Nat := {}
  for perm in permutations (List.range 6) do
    let p := perm.toArray
    if !movedRoot || p[0]! == 0 then
      for flips in [:32] do
        let move := fun v => 2*p[v/2]! + (v%2 ^^^ (((2*flips) >>> (v/2))%2))
        let vals := rows.map fun row => row.foldl (fun m e => m ||| edgeBit (move e.1) (move e.2)) 0
        for k in keys do images := images.insert (pack3 vals[k[0]!]! vals[k[1]!]! vals[k[2]!]!)
  let all := allFrames
  return reps.length == (if movedRoot then 40 else 22) &&
    all.size == 59580 && images.size == all.size && all.toList.all images.contains

theorem fixed_deletion_covered : classify false = true := by native_decide
theorem moved_deletion_covered : classify true = true := by native_decide
end WildFourFixedFrames
