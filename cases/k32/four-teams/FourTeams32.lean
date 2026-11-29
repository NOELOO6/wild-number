import Halves16
import Mathlib.Data.List.Defs

namespace WildFourTeams32
open WildHalves16 (full families edgeMask bit matchings)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Row := Array Nat
def digits (s : String) : Row := s.toList.toArray.map fun c => c.toNat-'0'.toNat
def template := digits "03222133300103300121103222112013"
def groupAt (i : Nat) := if i == 0 then 0 else if i < 5 then 1 else 2+(i-5)/3
def reps := ((include_str "root-families.txt").splitOn "\n").filterMap fun s =>
  if s.isEmpty then none else some (((s.splitOn " ").filterMap String.toNat?).toArray)
def bank := ((include_str "root-permutations.txt").splitOn "\n").filterMap fun s =>
  if s.isEmpty then none else some (digits s)
def matchId := full.zipIdx.foldl (fun (d : Std.HashMap Nat Nat) (p,i) =>
  d.insert (edgeMask p) i) {}
def relabel (perm : Row) (i : Nat) : Nat :=
  let edges := full[i]!.map fun (a,b) =>
    let x := perm[a]!
    let y := perm[b]!
    (min x y,max x y)
  (matchId.get? (edgeMask edges)).get!
def orbitRows :=
  let perms := ((List.range' 1 7).permutations.map fun p => (0::p).toArray)
  perms.foldl (fun (s : Std.HashSet (List Nat)) g => reps.foldl
    (fun acc f => acc.insert ((f.map (relabel g)).toList.mergeSort (·≤·))) s) {}
def catalogue := families.length == 6240 && reps.length == 7 &&
  families.all (fun f => orbitRows.contains (f.mergeSort (·≤·)))
def scale := 1991485440000
def pairings : Row := #[1,0,1,0,3,0,15,0,105]
def factorials : Row := #[1,1,2,6,24,120,720,5040,40320]
def allTypes := ((List.range 4).permutations.filter fun p =>
  (List.range 4).all (fun i => p[p[i]!]! == i)).mergeSort (·≤·)
def fixedTypes := allTypes.filter (fun p => p[0]! == 0)
def moveTypes := allTypes.filter (fun p => p[0]! != 0)

/-- Merge the layout blocks joined by the prescribed matching on team zero.
    Then delete its eight ports. The other teams have uniform independent
    matching choices on the cycles of the quotient. -/
def blocks (home : Option Nat) : Array Row := Id.run do
  let mut labels := Array.range 11
  let ports := (template.toList.zipIdx.filterMap (fun (v,i) =>
    if v == 0 then some (groupAt i) else none)).toArray
  if let some i := home then
    for (x,y) in full[i]! do
      let a := labels[ports[x]!]!
      let b := labels[ports[y]!]!
      labels := labels.map (fun v => if v==b then a else v)
  let mut counts := Array.replicate 11 (Array.replicate 4 0)
  for (v,i) in template.toList.zipIdx do
    if v != 0 || home.isNone then
      counts := counts.modify labels[groupAt i]! (fun a => a.modify v (·+1))
  return ((labels.toList.eraseDups).map (fun x => counts[x]!)).toArray

def matchingCount (v : Row) (q : List Nat) :=
  (List.range 4).foldl (fun n i =>
    let j := q[i]!
    if i == j then n * pairings[v[i]!]!
    else if i<j then if v[i]! == v[j]! then n*factorials[v[i]!]! else 0 else n) 1

/-- Count by the component of the least block of each nonempty subset. -/
def bad (rows : Array Row) (q : List Nat) : Nat := Id.run do
  let mut sums := #[Array.replicate 4 0]
  let mut raw := #[1]
  let mut conn := #[1]
  for s in [1:bit rows.size] do
    let rest := s &&& (s-1)
    let k := (s ^^^ rest).log2
    let v := (sums[rest]!.zip rows[k]!).map (fun (x,y) => x+y)
    sums := sums.push v
    let mass := matchingCount v q
    let mut losses := 0
    if mass != 0 then
      let mut submask := rest
      while submask != 0 do
        losses := losses+raw[submask]!*conn[s ^^^ submask]!
        submask := (submask-1) &&& rest
    conn := conn.push (mass-losses)
    raw := raw.push mass
  let total := raw.back!
  if total == 0 || scale%total != 0 then return scale+1
  return (total-conn.back!)*(scale/total)

def homeCosts := fixedTypes.toArray.map fun p => (Array.range full.length).map
  (fun i => bad (blocks (some i)) p)
def movingCosts := moveTypes.toArray.map (bad (blocks none))
def weight (a : Nat) (v : Row) (p : List Nat) :=
  let moved := (List.range 4).filter (fun i => i != p[i]!)
  if moved.isEmpty then a else
    let first := moved.head!
    let d := first ^^^ p[first]!
    if moved.length == 2 then v[d]! else 8-v[d]!

def assignments : Nat → Row → List Row
  | 0, _ => [#[]]
  | k+1, weights => (List.range 4).flatMap fun j =>
    if weights[j]! == 0 then [] else
      (assignments k (weights.modify j (·-1))).map (·.push j)

def verifyProfiles (reordered : Array Row) := Id.run do
  for a in [:8] do
    for x in [:8-a] do
      for y in [:x+1] do
        if a+x+y>7 then continue
        let z := 7-(a+x+y)
        if z>y then continue
        let w := weight a #[0,x,y,z]
        let offset := (moveTypes.zip movingCosts.toList).foldl (fun s (p,c) => s+w p*c) 0
        for types in assignments 7 ((fixedTypes.map w).toArray) do
          if !reordered.any (fun f => 20*(offset+(types.zip f).foldl
              (fun s (t,m) => s+homeCosts[t]![m]!) 0) ≤ 19*scale) then return false
  return true

def properBank := bank.all fun p => p[0]! == 0 && p.toList.mergeSort (·≤·) == List.range 8

theorem rooted_family_census : catalogue=true := by native_decide
theorem every_profile : properBank=true ∧
    reps.all (fun f => verifyProfiles ((bank.map (fun g => f.map (relabel g))).toArray))=true := by
  native_decide

end WildFourTeams32
