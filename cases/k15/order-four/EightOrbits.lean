import Std

/-! Exhaust the two eight-cycles on sixteen vertices, with vertex zero
prescribed as the singleton. Edges are encoded by their two endpoint bits. -/
namespace WildEightOrbits
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def rot (x : Nat) := x/8*8+(x+1)%8
def rotate (x : Nat) := ((x &&& 0x7f7f) <<< 1) ||| ((x &&& 0x8080) >>> 7)
def rotateN (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => rotate (rotateN x n)

def edge (a b : Nat) := (1 <<< a) ||| (1 <<< b)
def pairIndex (a b : Nat) := let hi := max a b; hi*(hi-1)/2+min a b
def moveN (v n : Nat) := (v/8)*8+(v%8+n)%8
def orbit (a b : Nat) : Nat :=
  if a/8 == b/8 then
    let d := max a b - min a b
    4*(a/8)+min d (8-d)-1
  else
    if a<8 then 8+(b%8+8-a)%8 else 8+(a%8+8-b)%8

structure E where
  endpoints : Nat
  orbitBit : Nat
  rotations : Array Nat
deriving Inhabited

def edgeData := (List.range 16).toArray.map fun a => (List.range 16).toArray.map fun b =>
  E.mk (edge a b) (1 <<< orbit a b) ((List.range 8).toArray.map fun j =>
    1 <<< pairIndex (moveN a j) (moveN b j))

def shuffle (seed : Nat) : Nat × Array Nat := Id.run do
  let mut state := seed
  let mut p := (List.range' 1 15).toArray
  for h in [:14] do
    let i := 14-h
    state := state*48271%2147483647
    let j := state%(i+1)
    p := p.swapIfInBounds i j
  return (state,p)

def losses (count : Nat) : Array Nat := Id.run do
  let mut tags := Array.replicate 65536 0
  let mut seed := 14813
  for h in [:count] do
    let (s,p) := shuffle seed
    seed := s
    let blocks := #[1] ++ (List.range 5).toArray.map fun i =>
      (1 <<< p[3*i]!) ||| (1 <<< p[3*i+1]!) ||| (1 <<< p[3*i+2]!)
    for i in [:6] do
      for j in [:i] do
        let mut t := blocks[i]! ||| blocks[j]!
        for _ in [:8] do
          tags := tags.modify t (· ||| (1 <<< h))
          t := rotate t
  return tags

structure Library where
  total : Nat := 0
  accepted : Nat := 0
  groups : Std.HashMap Nat (Array Nat) := {}

def record (edges : Array E) (lost : Array Nat) (full : Nat) (lib : Library) : Library := Id.run do
  let lib := {lib with total := lib.total+1}
  let base := edges.foldl (fun m e => m ||| e.rotations[0]!) 0
  for i in [1:8] do
    let img := edges.foldl (fun m e => m ||| e.rotations[i]!) 0
    if img < base || (img != base && img &&& base != 0) then return lib
  let mut blocked := 0
  for i in [:8] do
    for j in [:i] do
      let u := edges[i]!.endpoints ||| edges[j]!.endpoints
      blocked := blocked ||| lost[u]!
      for k in [:j] do blocked := blocked ||| lost[u ||| edges[k]!.endpoints]!
  let key := edges.foldl (fun m e => m ||| e.orbitBit) 0
  let vals := (lib.groups.getD key #[]).push (full ^^^ blocked)
  return {lib with accepted := lib.accepted+1, groups := lib.groups.insert key vals}

/-- Pair the least free vertex with every other free vertex. -/
def enumerate (data : Array (Array E)) (lost : Array Nat) (full : Nat) :
    Nat → List Nat → Array E → Library → Library
  | 0, rest, path, lib => if rest.isEmpty then record path lost full lib else lib
  | _+1, [], _, lib => lib
  | n+1, a::rest, path, lib => rest.foldl (fun acc b =>
      enumerate data lost full n (rest.erase b) (path.push data[a]![b]!) acc) lib

structure Audit where
  covers : Nat := 0
  palettes : Nat := 0
  missed : Nat := 0
deriving Repr, BEq

def blockedVariants : List (Array Nat) → Nat → Nat
  | [], good => if good == 0 then 1 else 0
  | choices::rest, good => choices.foldl (fun n g => n+blockedVariants rest (good &&& g)) 0

def cover (buckets : Array (Array (Nat × Array Nat))) (full : Nat) :
    Nat → Nat → List (Array Nat) → Nat → Audit → Audit
  | fuel, remaining, chosen, mult, audit => Id.run do
    if remaining == 0 then
      return ⟨audit.covers+1, audit.palettes+mult, audit.missed+blockedVariants chosen full⟩
    match fuel with
    | 0 => return audit
    | k+1 =>
      let bit := remaining &&& (Nat.xor remaining (remaining-1))
      return buckets[bit.log2]!.foldl (fun a (mask, wins) =>
        if mask &&& remaining == mask then
          cover buckets full k (remaining ^^^ mask) (wins::chosen) (mult*wins.size) a
        else a) audit

def verify : Bool := Id.run do
  let full := (1 <<< 512)-1
  let lib := enumerate edgeData (losses 512) full 8 (List.range 16) #[] {}
  if lib.total != 2027025 || lib.accepted != 14317 || lib.groups.size != 750 then return false
  let mut byBit := Array.replicate 16 #[]
  for (key,wins) in lib.groups.toList do
    for j in [:16] do
      if key.testBit j then byBit := byBit.modify j (·.push (key,wins))
  let res := cover byBit full 16 65535 [] 1 {}
  return res == ⟨56616,1709056,0⟩

theorem two_eight_cycles_every_palette_has_a_layout : verify = true := by native_decide

end WildEightOrbits
