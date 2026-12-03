import HighDegree40

namespace WildTwoCenters
open Score39
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def ran := Array.range
def bit (i : Nat) := (1 : Nat) <<< i
def edges := (ran 7).flatMap fun i => ((ran 7).filter (i < ·)).map fun j => bit i ||| bit j
def splits := (ran 127).filter fun a => a % 4 == 2 && (BlockCatalogue.points a).size == 3
def doubles := (ran 21).flatMap fun i => ((ran 21).filter fun j =>
  i < j && edges[i]! &&& edges[j]! == 0).map fun j => 22*i+j

def edgeRole (e a : Nat) :=
  if e.testBit 0 then (if e &&& a != 0 then 0 else 1)
  else if e &&& a == e then 2 else if e &&& a != 0 then 3 else 4

def kind (p a : Nat) :=
  let u := edgeRole edges[p/22]! a
  let v := edgeRole edges[p%22]! a
  kinds.toList.idxOf ((ran 5).map (fun i =>
    (if u == i then 1 else 0) + (if v == i then 1 else 0)))

def narrow := Parity40.remaining.filter (fun r => Score40.cross r == 1)
def key (r : Array Nat) := doubleTypes.foldr (fun i n => r[i]!+5*n) 0
def target := narrow.flatMap (fun r => #[key r,key (swapped r)])
def weight := (ran 462).map fun p => splits.map fun a =>
  if doubles.contains p then 5^(doubleTypes.toList.idxOf (kind p a)) else 0

structure Frame where
  ds : Array Nat
  used : Nat
deriving Inhabited

def add (f : Frame) (choices : List Nat) : Nat → Array Frame
  | 0 => #[f]
  | left+1 => Id.run do
    let mut out := #[]
    for (p,q) in choices.zipIdx do
      let mask := bit (p/22) ||| bit (p%22)
      if mask &&& f.used == 0 then
        out := out ++ add ⟨f.ds.push p,f.used ||| mask⟩ (choices.drop (q+1)) left
    return out

def frames (r : Array Nat) := doubleTypes.foldl (fun fs t =>
    if r[t]! == 0 then fs else fs.flatMap fun f =>
      add f (doubles.filter (fun p => kind p 14 == t)).toList r[t]!) #[⟨#[],0⟩]

/-- One color completed by pairing open interior points in order to exterior
    points, then pairing the unused exterior points consecutively. Every
    other completion of this interior matching permutes the exterior points. -/
def representativeMatching (p : Nat) : Array Nat × List Nat := Id.run do
  let i := p/22
  let j := p%22
  let fixed := if j == 21 then #[edges[i]!] else #[edges[i]!,edges[j]!]
  let inside := fixed.foldl (· ||| ·) 0
  let free := (ran 7).filter (fun v => !inside.testBit v)
  let bridges := free.zipIdx.map (fun (v,k) => bit v ||| bit (7+k))
  let k := 7+free.size
  let exterior := (ran ((16-k)/2)).map (fun v => bit (k+2*v) ||| bit (k+2*v+1))
  let m := (fixed ++ bridges ++ exterior).toList
  return (free,m)

def degreeRows (p : Nat) : Array (Array Nat) := Id.run do
  if p%22 != 21 && !doubles.contains p then return #[]
  let (free,m) := representativeMatching p
  let inside := free.foldl (fun acc v => acc ^^^ bit v) 127
  let k := 7+free.size
  return splits.map fun a => Id.run do
    let marks := Endgame.blocked m a (126 ^^^ a)
    let degree (v : Nat) := (marks.filter (fun t => t.testBit v)).length
    -- A positive entry stores one plus the degree. Zero means unavailable.
    return ((ran 7).map fun v => if inside.testBit v then 0
      else 1 + degree (7 + free.toList.idxOf v)).push (1 + degree k)

def degrees := (ran 462).map degreeRows

/-- The distinguished exterior point has one partner in each matching. Each
    interior point occurs as its partner in exactly one of the fifteen colors. -/
def bound (colors : Array Nat) (a b : Nat) := Id.run do
  let mut dp := (Array.replicate 128 0).set! 0 1
  for c in colors do
    let r := degrees[c]![a]!
    let s := degrees[c]![b]!
    let mut next := Array.replicate 128 0
    for m in [:128] do
      let old := dp[m]!
      if old > 0 then
        for v in [:8] do
          if r[v]! != 0 && (v == 7 || !m.testBit v) then
            let u := if v == 7 then m else m ||| bit v
            next := next.set! u (max next[u]! (old + r[v]! + s[v]! - 2))
    dp := next
  return dp[127]! - 1

def check := Id.run do
  let mut total := 0
  let mut paired := 0
  let mut highest := 0
  for r in narrow do
    for f in frames r do
      total := total+1
      let starts := (ran splits.size).filter (fun k =>
        target.contains (f.ds.foldl (fun s p => s+weight[p]![k]!) 0))
      if starts.size == 0 || starts.size > 2 then return (0,0,0)
      if starts.size == 2 then
        paired := paired+1
        let cs := f.ds ++ (((ran 21).filter (fun i => !f.used.testBit i)).map fun i => 22*i+21)
        highest := max highest (bound cs starts[0]! starts[1]!)
  return (total,paired,highest)

theorem distinct_centers_check : check = (58968,1296,49) := by native_decide
#print axioms distinct_centers_check
end WildTwoCenters
