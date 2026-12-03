import Std

/-! Finite frame classification for a six-fixed involution of a completed K15 coloring.
Vertex 5 is the auxiliary origin on K6. Ring 0, point 0 is the origin for a moved
deletion. The digits of a representative have exactly the order used by fixed_frames.py. -/
namespace WildSixFixedFrames

set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev Row := List (Nat × Nat)
abbrev Frame := Array Nat

def edgeBit (a b : Nat) : Nat :=
  let hi := max a b
  1 <<< (hi * (hi - 1) / 2 + min a b)

def rowMask (r : Row) := r.foldl (fun m e => m ||| edgeBit e.1 e.2) 0

def fixedRow (c : Nat) : Row :=
  [(5,c), ((c+1)%5,(c+4)%5), ((c+2)%5,(c+3)%5)]

def fixedMasks := ((List.range 5).map (rowMask ∘ fixedRow)).toArray

/-- Pair the least of four free rings with the partner selected by j. -/
def ringPairs (c j : Nat) : List (Nat × Nat) :=
  let free := (List.range 5).erase c
  let a := free[0]!
  let b := free[j+1]!
  let rest := (free.erase a).erase b
  [(a,b),(rest[0]!,rest[1]!)]

def movingRow (c digit : Nat) : Row :=
  (2*c,2*c+1) :: ((ringPairs c (digit/4)).zip [digit/2%2,digit%2]).flatMap
    fun ((a,b),s) => [(2*a,2*b+s), (2*a+1,2*b+(1-s))]

def rows := ((List.range 5).map fun c => ((List.range 12).map (movingRow c)).toArray).toArray
def masks := rows.map (fun r => r.map rowMask)

def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys) :: (insertEverywhere x ys).map (y::·)

def permutations : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (permutations xs).flatMap (insertEverywhere x)

def colorActions (moved : Bool) : List (Array Nat) := Id.run do
  let mut acts := []
  for perm in permutations (List.range 6) do
    let p := perm.toArray
    if moved || p[5]! == 5 then
      let colors := ((List.range 5).map fun c =>
        fixedMasks.toList.idxOf (rowMask ((fixedRow c).map fun (a,b) => (p[a]!,p[b]!)))).toArray
      if colors.all (· < 5) && (!moved || colors[0]! == 0) then
        acts := colors :: acts
  return acts

def options6 (c : Nat) : List Nat := (List.range 3).map fun j =>
  rowMask ((5,c) :: ringPairs c j)

def extendMasks (sets : List (List Nat)) (occupied : Nat) (path : List Nat) : List (List Nat) :=
  match sets with
  | [] => [path.reverse]
  | x :: xs => x.flatMap fun m =>
      if occupied &&& m == 0 then extendMasks xs (occupied ||| m) (m::path) else []

/-- The exhaustive K6 factorization list is covered by actual relabelings fixing 5. -/
def checkBackbone : Bool := Id.run do
  let all := extendMasks ((List.range 5).map options6) 0 []
  let mut images : Std.HashSet (List Nat) := {}
  for perm in permutations (List.range 5) do
    let p := perm.toArray.push 5
    let img := (List.range 5).map fun c =>
      rowMask ((fixedRow c).map fun (a,b) => (p[a]!,p[b]!))
    images := images.insert img.mergeSort
  return all.length == 6 && images.size == 6 && all.all (fun f => images.contains f.mergeSort)

def weight (c : Nat) := 12^(4-c)
def frameCode (f : Frame) := (List.range 5).foldl (fun s c => s + weight c * f[c]!) 0

def allCodesAux (rest : List Nat) (used code : Nat) : List Nat :=
  match rest with
  | [] => [code]
  | c::cs => (List.range 12).flatMap fun d =>
    let m := masks[c]![d]!
    if used &&& m == 0 then allCodesAux cs (used ||| m) (code*12+d) else []

def shiftsFor (shift ring : Nat) := if ring == 0 then 0 else (shift >>> (ring-1)) % 2

/-- Precompute weighted destination digits. A missing image produces none. -/
def digitAction (p : Array Nat) (shift : Nat) : Option (Array (Array Nat)) := do
  let move := fun v => 2*p[v/2]! + ((v%2 + shiftsFor shift (v/2))%2)
  (← (List.range 5).mapM fun c => do
    let dst := p[c]!
    let digits ← (rows[c]!.toList).mapM fun r => do
      let mask := rowMask (r.map fun (a,b) => (move a,move b))
      let d ← masks[dst]!.findIdx? (· == mask)
      return weight dst * d
    return digits.toArray).toArray |> pure

def fixedReps : List Frame := [
  #[0,1,4,0,2], #[0,1,4,0,3], #[0,1,4,0,6], #[0,1,4,0,7], #[0,1,4,0,11],
  #[0,1,4,1,3], #[0,1,4,1,6], #[0,1,4,1,7], #[0,1,4,1,11], #[0,1,4,2,0],
  #[0,1,4,2,1], #[0,1,4,2,6], #[0,1,4,2,7], #[0,1,4,2,11], #[0,1,4,3,0],
  #[0,1,4,3,1], #[0,1,4,3,6], #[0,1,4,3,7], #[0,1,4,3,11], #[0,1,4,7,0],
  #[0,1,4,7,1], #[0,1,4,7,2], #[0,1,4,7,3], #[0,1,4,7,11], #[0,1,4,9,0],
  #[0,1,4,9,1], #[0,1,4,9,2], #[0,1,4,9,3], #[0,1,4,9,6], #[0,1,4,11,0],
  #[0,1,4,11,1], #[0,1,4,11,2], #[0,1,4,11,3], #[0,1,4,11,7], #[0,1,5,0,3],
  #[0,1,5,0,6], #[0,1,5,0,7], #[0,1,5,0,11], #[0,1,5,1,2], #[0,1,5,1,6],
  #[0,1,5,1,7], #[0,1,5,1,11], #[0,1,5,2,0], #[0,1,5,2,6], #[0,1,5,2,7],
  #[0,1,5,2,11], #[0,1,5,3,6], #[0,1,5,3,7], #[0,1,5,3,11], #[0,1,5,6,1],
  #[0,1,5,6,2], #[0,1,5,9,0], #[0,1,5,9,1], #[0,1,5,9,2], #[0,1,5,9,3],
  #[0,1,5,11,0], #[0,1,5,11,1], #[0,1,5,11,2], #[0,1,5,11,3], #[0,1,8,0,2],
  #[0,1,8,0,3], #[0,1,8,0,9], #[0,1,8,0,11], #[0,1,8,1,2], #[0,1,8,1,3],
  #[0,1,8,1,9], #[0,1,8,1,11], #[0,1,8,2,0], #[0,1,8,2,1], #[0,1,8,2,9],
  #[0,1,8,2,11], #[0,1,8,3,0], #[0,1,8,3,1], #[0,1,8,3,11], #[0,1,8,11,0],
  #[0,1,8,11,1], #[0,1,8,11,2], #[0,1,8,11,3], #[0,1,9,0,3], #[0,1,9,0,11],
  #[0,1,9,1,2], #[0,1,9,1,9], #[0,1,9,2,0], #[0,1,9,3,1], #[0,1,9,3,11],
  #[0,4,1,4,2], #[0,4,1,4,3], #[0,4,1,4,6], #[0,4,1,4,7], #[0,4,1,5,2],
  #[0,4,1,5,3], #[0,4,1,5,6], #[0,4,1,5,7], #[0,4,1,6,2], #[0,4,1,6,4],
  #[0,4,1,6,5], #[0,4,1,7,2], #[0,4,1,7,3], #[0,4,1,7,4], #[0,4,1,7,5],
  #[0,4,1,9,2], #[0,4,1,9,3], #[0,4,1,9,4], #[0,4,1,9,7], #[0,4,1,11,2],
  #[0,4,1,11,3], #[0,4,1,11,6], #[0,4,8,4,0], #[0,4,8,4,1], #[0,4,8,4,2],
  #[0,4,8,4,3], #[0,4,8,5,1], #[0,4,8,5,2], #[0,4,8,5,3], #[0,4,8,6,1],
  #[0,4,8,6,2], #[0,4,8,6,3], #[0,4,8,7,1], #[0,4,8,7,2], #[0,4,8,7,3],
  #[0,4,9,4,0], #[0,4,9,4,3], #[0,4,9,5,0], #[0,4,9,5,3], #[0,4,9,6,1],
  #[0,4,10,5,2], #[0,4,10,5,3], #[0,4,10,7,2], #[0,4,11,4,0], #[0,8,1,11,3],
  #[8,0,8,0,8], #[8,0,8,0,9], #[8,0,8,0,11], #[8,0,8,1,9], #[8,0,8,1,10],
  #[8,0,8,1,11], #[8,0,8,2,9], #[8,0,8,2,11], #[8,0,9,3,10], #[8,0,10,1,9]]

def movedReps : List Frame := [
  #[0,1,4,0,2], #[0,1,4,0,3], #[0,1,4,0,6], #[0,1,4,0,7], #[0,1,4,0,11],
  #[0,1,4,1,2], #[0,1,4,1,3], #[0,1,4,1,6], #[0,1,4,1,7], #[0,1,4,1,11],
  #[0,1,4,2,0], #[0,1,4,2,1], #[0,1,4,2,6], #[0,1,4,2,7], #[0,1,4,2,11],
  #[0,1,4,3,0], #[0,1,4,3,1], #[0,1,4,3,6], #[0,1,4,3,7], #[0,1,4,3,11],
  #[0,1,4,7,0], #[0,1,4,7,1], #[0,1,4,7,2], #[0,1,4,7,3], #[0,1,4,7,11],
  #[0,1,4,9,0], #[0,1,4,9,1], #[0,1,4,9,2], #[0,1,4,9,3], #[0,1,4,9,6],
  #[0,1,4,11,0], #[0,1,4,11,2], #[0,1,4,11,3], #[0,1,4,11,7], #[0,1,5,0,2],
  #[0,1,5,0,3], #[0,1,5,0,6], #[0,1,5,0,7], #[0,1,5,0,11], #[0,1,5,1,2],
  #[0,1,5,1,3], #[0,1,5,1,6], #[0,1,5,1,7], #[0,1,5,2,0], #[0,1,5,2,1],
  #[0,1,5,2,6], #[0,1,5,2,7], #[0,1,5,3,0], #[0,1,5,3,1], #[0,1,5,3,6],
  #[0,1,5,3,7], #[0,1,5,3,11], #[0,1,5,6,0], #[0,1,5,6,1], #[0,1,5,6,2],
  #[0,1,5,6,3], #[0,1,5,9,1], #[0,1,5,9,2], #[0,1,5,11,3], #[0,4,6,1,2],
  #[0,4,6,1,3], #[0,4,6,1,4], #[0,4,6,1,5], #[0,4,6,1,6], #[0,4,6,1,7],
  #[0,4,6,3,0], #[0,4,6,3,4], #[0,4,6,3,5], #[0,4,6,3,6], #[0,4,6,3,7],
  #[0,4,7,1,2], #[0,4,7,1,4], #[0,4,7,1,5], #[0,4,7,1,6], #[0,4,7,1,7],
  #[0,4,7,3,4], #[0,4,7,3,5], #[0,4,7,3,6], #[0,4,7,3,7], #[0,4,8,1,5],
  #[0,4,8,1,7], #[0,4,8,4,0], #[0,4,8,4,1], #[0,4,8,4,2], #[0,4,8,4,3],
  #[0,4,8,5,1], #[0,4,8,5,2], #[0,4,8,5,3], #[0,4,8,6,2], #[0,4,8,6,3],
  #[0,4,9,1,4], #[0,4,9,1,6], #[0,4,9,3,4], #[0,4,9,4,1], #[0,4,9,4,2],
  #[0,4,9,4,3], #[0,4,9,5,2], #[0,4,9,6,0], #[0,4,9,6,1], #[0,4,9,7,0],
  #[0,4,10,1,7], #[0,4,10,4,2], #[0,4,10,4,3], #[0,4,10,5,3], #[0,4,10,6,1],
  #[0,4,10,7,1], #[0,4,11,1,6], #[0,4,11,4,3]]

def check (moved : Bool) : Bool := Id.run do
  let reps := if moved then movedReps else fixedReps
  let colors := colorActions moved
  if colors.length != (if moved then 24 else 20) || !decide colors.Nodup then return false
  let mut actions := #[]
  for p in colors do
    for shift in List.range 16 do
      let some act := digitAction p shift | return false
      actions := actions.push act
  let mut images : Std.HashSet Nat := {}
  for f in reps do
    if images.contains (frameCode f) || f.size != 5 || !f.all (· < 12) then return false
    for act in actions do
      let img := act[0]![f[0]!]! + act[1]![f[1]!]! + act[2]![f[2]!]! +
        act[3]![f[3]!]! + act[4]![f[4]!]!
      images := images.insert img
  let all := allCodesAux (List.range 5) 0 0
  return reps.length == (if moved then 108 else 140) && all.length == 37248 &&
    images.size == 37248 && all.all images.contains

theorem six_point_backbone : checkBackbone = true := by native_decide
theorem fixed_deletion_frames : check false = true := by native_decide
theorem moved_deletion_frames : check true = true := by native_decide

end WildSixFixedFrames
