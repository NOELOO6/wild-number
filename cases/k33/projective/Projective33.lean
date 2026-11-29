import Std

namespace WildGroups.Projective33
set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev Perm := Array Nat
def points := List.range 33
def field := List.range 32
def nonzero := List.range' 1 31
def bit (i : Nat) := 1 <<< i

/-- Polynomial multiplication modulo X^5+X^2+1. -/
def multiply (a b : Nat) : Nat := Id.run do
  let mut x := a
  let mut total := 0
  for i in [:5] do
    if b &&& bit i != 0 then total := total ^^^ x
    x := x <<< 1
    if x &&& 32 != 0 then x := x ^^^ 37
  return total

def times := (field.map fun x => (field.map (multiply x)).toArray).toArray
def inverse := (field.map fun x => (nonzero.find? (fun y => times[x]![y]! == 1)).getD 0).toArray
def quotient (a b : Nat) := if b == 0 then 32 else times[a]![inverse[b]!]!

def project (a b c d : Nat) : Perm :=
  ((field.map fun x => quotient (times[a]![x]! ^^^ b) (times[c]![x]! ^^^ d)) ++ [quotient a c]).toArray

/-- Determinant-one, trace-zero matrices other than the identity. -/
def partners := (field.flatMap fun s => field.filterMap fun t =>
  if s == 0 && t == 0 then none else
    let a := 1 ^^^ times[s]![t]!
    some (project a times[s]![s]! times[t]![t]! a)).toArray

/-- Determinant one and trace one give order three. Choosing the even
representative a of the pair {a,a+1} takes one generator per inverse pair. -/
def thirds := ((field.filter (fun a => a%2==0)).flatMap fun a => nonzero.map fun b =>
  let d := a ^^^ 1
  project a b (quotient (1 ^^^ times[a]![d]!) b) d).toArray

def layout (p : Perm) : Array Nat := Id.run do
  let mut block := Array.replicate 33 0
  let mut size := 0
  for x in points do
    let y := p[x]!
    let z := p[y]!
    if x < y && x < z then
      block := ((block.set! x size).set! y size).set! z size
      size := size+1
  return block

/-- Component labels on the eleven wild triples. -/
def connected (block partner : Array Nat) : Bool := Id.run do
  let mut parts := (List.range 11).toArray
  let mut components := 11
  for x in points do
    let y := partner[x]!
    if x < y then
      let a := parts[block[x]!]!
      let b := parts[block[y]!]!
      if a != b then
        parts := parts.map (fun i => if i==a then b else i)
        components := components-1
        if components==1 then return true
  return false

def badRows : Array (List Nat) := Id.run do
  let ps := partners
  return thirds.map fun p =>
    let block := layout p
    (List.range ps.size).filter (fun j => !connected block ps[j]!)

def columns : Array Nat := Id.run do
  let mut masks := Array.replicate 1023 0
  for (r,i) in badRows.zipIdx do
    for p in r do masks := masks.modify p (· ||| bit i)
  return masks

def compatible (p q : Perm) := points.all (fun i => p[i]! != q[i]!)

def pairIncidence : Bool := Id.run do
  let masks := columns
  let ps := partners
  for i in [:1023] do
    for j in [i+1:1023] do
      if masks[i]! &&& masks[j]! == 0 && compatible ps[i]! ps[j]! then return false
  return true

def secondary := [[13,27,11],[32,2,3],[5,4,22],[29,17,20],[31,8,0],[15,12,24],[14,7,10],[28,18,9],[6,25,26],[16,23,21],[1,30,19]]

/-- Transport a second drawing along a 33-cycle obtained from two partners. -/
def secondCheck (row : List Nat) (ps : Array Perm) : Bool := Id.run do
  let p := ps[row[0]!]!
  for j in row do
    let q := ps[j]!
    let mut x := 0
    let mut orbit := #[]
    for _ in [:33] do
      orbit := orbit.push x
      x := p[q[x]!]!
      if x==0 then break
    if orbit.size==33 then
      let mut block := Array.replicate 33 0
      for (group,i) in secondary.zipIdx do
        for v in group do block := block.set! orbit[v]! i
      return row.all (fun k => connected block ps[k]!)
  return false

def counts : Bool := Id.run do
  let rs := badRows
  let mut degrees := Array.replicate 1023 0
  for r in rs do
    if r.length != 33 then return false
    for v in r do degrees := degrees.modify v (·+1)
  return rs.size==496 && degrees.all (·==16)

theorem valid_tables : partners.size=1023 ∧ thirds.size=496 ∧
    partners.all (fun p => points.all (fun i => p[p[i]!]! == i) &&
      points.countP (fun i => p[i]! == i) == 1) = true ∧
    thirds.all (fun p => points.all (fun i => p[p[p[i]!]!]! == i && p[i]! != i)) = true ∧
    secondary.flatten.mergeSort = points := by native_decide

theorem incidence_counts : counts = true := by native_decide
theorem compatible_pair_has_row : pairIncidence = true := by native_decide
theorem saturated_rows_pass : badRows.all (fun r => secondCheck r partners) = true := by native_decide

/-- At most 32 partners on a nonempty row implies the contribution of this
row to the ordered pair count is at most 32 times its excess over one. -/
theorem row_bound (k : Nat) (cap : k≤32) : k*(k-1) ≤ 32*(k-1) := Nat.mul_le_mul_right _ cap

#print axioms incidence_counts
#print axioms compatible_pair_has_row
#print axioms saturated_rows_pass
end WildGroups.Projective33
