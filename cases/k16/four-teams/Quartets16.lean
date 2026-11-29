import Std

namespace WildQuartets16
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def indices := List.range 4
abbrev Counts := Array Nat
def digits (s : String) := (s.toList.map (fun c => c.toNat-'0'.toNat)).toArray
def layout (s : String) := ((s.splitOn " ").map digits).toArray
def fact : Array Nat := #[1,1,2,6,24]
def pairing : Array Nat := #[1,0,1,0,3]

/-- Order the teams by binary labels 0,1,2,3. The complementary edge
    classes have endpoint XORs 1,2,3. -/
def swaps (d a : Nat) := indices.map fun i =>
  if i == a || i == (a ^^^ d) then i ^^^ d else i
def doubleSwap (d : Nat) := indices.map (fun i => i ^^^ d)

def ways (teams : Counts) (p : List Nat) := indices.foldl (fun acc i =>
  let j := p[i]!
  let n := teams[i]!
  if i == j then acc*pairing[n]! else if i < j then
    if n == teams[j]! then acc*fact[n]! else 0 else acc) 1

/-- Component containing the least block. Its proper supports and their
    complementary matchings partition all disconnecting outcomes. -/
def bad (rows : Array Counts) (p : List Nat) : Nat := Id.run do
  let mut raw := #[1]
  let mut connected := #[1]
  for mask in [1:64] do
    let q := (indices.map fun i => ((List.range 6).filter fun k =>
      mask.testBit k).foldl (fun v k => v+rows[k]![i]!) 0).toArray
    let all := ways q p
    let least := mask ^^^ (mask &&& (mask-1))
    let mut missed := 0
    for u in [1:mask] do
      if u &&& mask == u && u &&& least != 0 then
        missed := missed+connected[u]!*raw[mask ^^^ u]!
    raw := raw.push all
    connected := connected.push (all-missed)
  return (raw[63]!-connected[63]!)*(5184/raw[63]!)

def profiles : List (Nat × Nat × Nat × Nat × String) :=
  [(0,1,1,1,"1000 0003 0021 0210 1110 2100"),
   (0,2,1,0,"1000 0030 0102 0210 1101 2001"),
   (0,3,0,0,"1000 0003 0120 0201 1110 2010"),
   (1,1,1,0,"1000 0012 0120 0201 1110 2001"),
   (1,2,0,0,"1000 0012 0120 0201 1110 2001"),
   (2,1,0,0,"1000 0012 0120 0201 1110 2001"),
   (3,0,0,0,"1000 0012 0120 0201 1011 2100")]

def covers (a b c e : Nat) := profiles.any (fun (x,y,z,w,_) =>
  x == a && y == b && z == c && w == e)

def result (entry : Nat × Nat × Nat × Nat × String) : Nat × Bool := Id.run do
  let (a,x,y,z,s) := entry
  let rows := layout s
  let counts := #[0,x,y,z]
  let mut fail := a*bad rows indices
  for d in [1:4] do
    let v := counts[d]!
    let other := if d == 1 then 2 else 1
    fail := fail+v*(bad rows (swaps d 0)+bad rows (swaps d other))+
      (4-v)*bad rows (doubleSwap d)
  let shape := rows[0]! == #[1,0,0,0] && (rows.toList.drop 1).all
    (fun g => g.toList.sum == 3) && indices.all (fun i => (rows.map (·[i]!)).toList.sum == 4)
  return (fail,shape)

theorem census :
    (List.range 4).all (fun a => (List.range 4).all (fun x =>
      (List.range 4).all (fun y => (List.range 4).all (fun z =>
        a+x+y+z != 3 || x < y || y < z || covers a x y z)))) = true ∧
    profiles.all (fun p => (result p).1 ≤ 3816 && (result p).2) = true := by native_decide

end WildQuartets16
