import Score42
import Parity40

namespace Parity41
open Parity40
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def reclassify (i : Nat) := if i == 4 then 0 else family[i]!

def hard := (Score42.results 41).filter (fun (r,t) => t == 1 && r[4]! + r[6]! == 1)
def covered := hard.filter (fun (r,_) => Score40.cross r == 2)
def counts (r : Array Nat) := Id.run do
  let mut q := Array.replicate 7 0
  for i in [:14] do
    let j := reclassify i
    q := q.set! j (q[j]! + r[i]!)
  return q

theorem profiles : hard.size = 11 ∧ covered.size = 6 ∧
    hard.all (fun (r,_) => r[0]! == 0 && (Score40.cross r == 1 || Score40.cross r == 2) &&
        r[4]! == 1 && r[6]! == 0) = true ∧
    (hard.filter (fun (r,_) => Score40.cross r == 1)).all (fun (r,_) =>
        counts r == #[4,2,3,0,1,4,1]) = true ∧
    covered.all (fun (r,_) => counts r == #[4,3,2,0,2,4,0]) = true := by native_decide

/-- Local inequalities for slack in the mixed-edge bound and deviation
    from the baseline in the triple-minus-edge count. -/
def chargeRule (i : Nat) : Bool := Id.run do
  let k := reclassify i
  if k == 3 || i == 6 then return true
  let pairs := Endgame.edgeSet Score39.examples[i]!
  let r := (pairs.find? (fun p => p &&& 1 != 0)).get! >>> 7
  let outside := (pairs.filter (fun p => p &&& 127 == 0)).map (· >>> 7)
  let marks := (Endgame.blocked pairs 14 112).map (· >>> 7)
  for s in fives do
    let even := (marks.filter (fun t => meet t s % 2 == 0)).length
    if even > 1 then continue
    let m := (outside.filter (fun t => meet t s == 1)).length
    let e := (outside.filter (fun t => meet t s == 2)).length
    let b := (marks.filter (fun t => meet t s == 3)).length
    let slack : Int := (if r &&& s == 0 then 2 else 0) - (m:Int)
    if slack < -(even:Int) then return false
    if k == 6 then
      if even == 0 && slack < 2 then return false
      if even == 1 && slack ≤ 0 then
        if !(b == 0 && ((m == 2 && e == 1) || (m == 3 && e == 0))) then return false
      continue
    let delta : Int := (b:Int) - e - (if k == 1 then 1 else if k == 4 then -1 else 0)
    if even == 0 && slack == 0 then
      if delta < 0 then return false
      if delta == 0 then
        let ok := match k with
          | 0 => r &&& s != 0 && e == 2 && b == 2
          | 1 => b == e+1
          | 2 => b == e
          | 4 => e == 1 && b == 0
          | _ => e == 0 && b == 0
        if !ok then return false
    if even == 0 && slack == 1 then
      if delta < -1 then return false
      if delta == -1 && !(k == 5 && m == 1 && e == 1 && b == 0) then return false
    if even == 1 && slack == 0 then
      if delta < -1 then return false
      if delta == -1 && !(k == 0 && m == 2 && e == 1 && r &&& s == 0) then return false
    if even == 1 && slack == -1 then
      if delta < 0 then return false
      if delta == 0 && !(k == 2 || (k == 0 && m == 3 && r &&& s == 0)) then return false
  return true

theorem charges : (Array.range 14).all chargeRule = true := by native_decide

def mixed (e : Nat) := e ≥ 32 && e &&& 31 != 0

/-- A D color with a single even mark. -/
def exceptionalD : Array Row := Id.run do
  let mut out := #[]
  for r in singles.filter (· ≥ 32) do
    let es := edges.filter (fun t => t &&& r == 0)
    for a in es do
      for b in es do
        if b ≤ a || a &&& b != 0 then continue
        for c in es do
          if c ≤ b || (a+b) &&& c != 0 then continue
          let ps := #[a,b,c]
          let m := (ps.filter mixed).size
          if m < 2 then continue
          let ts := (#[r+a,r+b,r+c,511-a-b-c]).filter oddTriples.contains
          if ts.size == 3 then out := add out (5+m) r ps ts
  return out

def exceptionalG : Array Row := Id.run do
  let mut out := #[]
  for a in edges.filter mixed do
    for b in edges.filter (· < 32) do
      if a &&& b != 0 then continue
      for t in oddTriples do
        if t ≥ 32 && t &&& (a+b) == 0 then
          out := add out 9 0 #[a,b] #[t]
  return out

def ordinary := Parity40.rows.filter fun r =>
  r.unit != 4096 && (r.unit != 1 ||
    ((edges.filter fun e => e < 32 && edgeBits #[e] &&& r.resources != 0).size == 2))

/-- The first ten mark bits are precisely the triples contained in S. -/
def omitted := (ordinary.filter fun r =>
    r.unit == 16 && (r.marks &&& 1023) != 0 &&
    (r.marks &&& 1023) &&& ((r.marks &&& 1023)-1) == 0).map
  fun r => { r with marks := r.marks ^^^ (r.marks &&& 1023), unit := (1:UInt64) <<< 24 }

def index := rowIndex (ordinary ++ omitted ++ exceptionalD ++ exceptionalG)

def trial (quota : UInt64) := refute index 15 (((1:UInt64) <<< 45)-1)
  (((1:UInt64) <<< 40)-1) quota

theorem resource_check : exceptionalD.size = 960 ∧ exceptionalG.size = 720 ∧
    (oddTriples.extract 0 10).all (· < 32) = true := by native_decide

/-- Digits from low to high count D, I, C, O, F, G, a shortened I, a D
    with two mixed edges, a D with three mixed edges, and a G with one. -/
theorem no_cover : trial 0x1420224 = true ∧ trial 0x10420233 = true ∧
    trial 0x1100320233 = true := by native_decide

end Parity41
#print axioms Parity41.no_cover
