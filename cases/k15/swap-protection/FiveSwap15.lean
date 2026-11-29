import Std

namespace FiveSwap15
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def bit (i : Nat) := 1 <<< i
def low (n : Nat) := n &&& (n ^^^ (n-1))
def full := bit 54-1
def start : Array Nat := #[7,56,448,3584,28672]
def special : Array Nat := #[1,0,3,2,5,4,7,6,9,8,12,15,10,14,13,11]

def count (s : Nat) : Nat :=
  let a := s-((s >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333)+((a >>> 2) &&& 0x3333333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  let d := c+(c >>> 8)
  let e := d+(d >>> 16)
  (e+(e >>> 32)) &&& 255

def record (tab : Array Nat) (groups : Array Nat) (move : Nat) : Array Nat := Id.run do
  let mut a := tab
  for i in [:5] do
    let root := groups[i]! ||| bit 15
    a := a.modify root (· ||| bit move)
    for j in [:i] do
      let side := groups[i]! ||| groups[j]!
      a := a.modify side (· ||| bit move)
  return a

def lookup : Array Nat := Id.run do
  let mut a := record (Array.replicate 65536 0) start 54
  for x in [:6] do
    for y in [6:15] do
      let swap := bit x ||| bit y
      let blocks := (start.modify (x/3) (· ^^^ swap)).modify (y/3) (· ^^^ swap)
      a := record a blocks (9*x+y-6)
  return a

def extra (tab : Array Nat) (e : Nat) (old : Array Nat) : Nat := Id.run do
  let mut n := 0
  for i in [:old.size] do
    let a := old[i]! ||| e
    n := n ||| tab[a]!
    for j in [:i] do n := n ||| tab[a ||| old[j]!]!
  return n

def losses (tab row : Array Nat) : Nat := Id.run do
  let mut es := #[]
  let mut n := 0
  for i in [:16] do
    if i<row[i]! then
      let e := bit i ||| bit row[i]!
      n := n ||| extra tab e es
      es := es.push e
  return n

def portBits : Array Nat := Id.run do
  let mut a := Array.replicate 256 0
  let mut j := 54
  for x in [6:15] do
    for y in [x+1:3*(x/3+1)] do
      if special[x]! != y then
        a := a.set! (16*x+y) (bit j)
        j := j+1
  return a

structure Census where
  total : Nat := 0
  connected : Nat := 0
  tight : Nat := 0
  violations : Nat := 0
  signatures : Std.HashSet Nat := {}
  deriving Inhabited

def visit (tab ports : Array Nat) (repairs : Nat) : Nat → Nat → Array Nat → Nat → Nat → Nat → Bool → Census → Census
  | 0, _, _, damage, outer, used, compatible, s =>
    let s := { s with total := s.total+1 }
    if damage &&& bit 54 != 0 then s
    else
      let s := { s with connected := s.connected+1 }
      let cap := 6+2*outer
      if count damage>cap then { s with violations := s.violations+1 }
      else if compatible && count (damage &&& repairs)==cap then
        { s with tight := s.tight+1, signatures := s.signatures.insert ((damage &&& repairs) ||| used) }
      else s
  | d+1, rem, es, damage, outer, used, compatible, s => Id.run do
    let a := low rem
    let x := a.log2
    let mut ys := rem ^^^ a
    let mut census := s
    for _ in [:15] do
      if ys==0 then break
      let b := low ys
      let y := b.log2
      let e := a ||| b
      census := visit tab ports repairs d (rem ^^^ e) (es.push e) (damage ||| extra tab e es)
        (outer+(if 6≤x && y<15 && x/3==y/3 then 1 else 0)) (used ||| ports[16*x+y]!)
        (compatible && special[x]! != y) census
      ys := ys ^^^ b
    return census

/-- Pick a least frequent uncovered coordinate, branch on every row containing
it and discard all intersecting rows. Each exact cover occurs in a branch. -/
def hasCover : Nat → Nat → Array Nat → Bool
  | 0, left, _ => left==0
  | k+1, left, available => Id.run do
    if left==0 || available.size<k+1 then return false
    let mut freq := Array.replicate 61 0
    for row in available do
      let mut mask := row
      for _ in [:20] do
        if mask==0 then break
        let b := low mask
        freq := freq.modify b.log2 (· + 1)
        mask := mask ^^^ b
    let mut pivot := (low left).log2
    for x in [:61] do
      if left &&& bit x != 0 && freq[x]! < freq[pivot]! then pivot := x
    if freq[pivot]! == 0 then return false
    let b := bit pivot
    for row in available do
      if row &&& b != 0 then
        if hasCover k (left ^^^ row) (available.filter fun other => row &&& other == 0) then return true
    return false

def verify : Bool := Id.run do
  let tab := lookup
  let repairs := full &&& (full ^^^ losses tab special)
  let s := visit tab portBits repairs 8 65535 #[] 0 0 0 true {}
  let signatures := s.signatures.toArray
  return count repairs==44 && s.total==2027025 && s.connected==1749600 &&
    s.violations==0 && s.tight==16320 && signatures.size==8272 &&
    signatures.all (fun r => count r≤20) && !hasCover 5 (repairs ||| (127 <<< 54)) signatures

end FiveSwap15
