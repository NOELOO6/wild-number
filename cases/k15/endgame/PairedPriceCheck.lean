import JointBlockers40
namespace WildPairedPrices
open WildTwoCenters WildFrameOrbits WildJointBlockers
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Bundle := Array Nat
def labels : Array Nat := #[0,1,2,3,5,6,7]
def permuted (xs : Array Nat) (p : List Nat) := p.toArray.map (fun i => xs[i-1]!)
def orders := (permutations 7).toArray.map (permuted labels)

def relabel (t : Nat) (order : Array Nat) :=
  (ran 9).foldl (fun m i => if t.testBit order[i]! then m ||| bit i else m) 0

def image (order : Array Nat) := (catalogue 68).toArray.map (fun t => relabel t order)
def first := image (#[8,4] ++ labels)
def second (p : Array Nat) := image (#[4,8] ++ p)

-- The four permutations keep the two named centers fixed. Two more
-- permutations send vertex 4 to every other degree-fourteen vertex.
def syms := #[#[0,1,2,3,4,5,6,7,8],#[0,2,1,3,4,5,6,7,8],
              #[0,1,2,3,4,5,7,6,8],#[0,2,1,3,4,5,7,6,8]]
def highSyms := #[#[0,1,2,3,4,5,6,7,8],#[0,1,2,3,5,4,6,7,8],
                  #[0,1,2,3,6,7,4,5,8],#[0,1,2,3,7,6,4,5,8]]
def symmetry (p : Array Nat) := p.toList.mergeSort (· ≤ ·) == List.range 9 &&
  (image p).all ((catalogue 68).contains ·)
theorem normalizations : syms.all symmetry = true ∧ highSyms.all symmetry = true ∧
    highSyms.map (fun s => s[4]!) = #[4,5,6,7] := by native_decide

def versions (p : Array Nat) := syms.flatMap (fun g => syms.map fun h =>
  labels.map fun i => g[p[labels.toList.idxOf h[i]!]!]!)

structure ColorData where
  free : Array Nat
  matching : List Nat
  s : Array Nat
  t : Array Nat
  together : Array Nat
deriving Inhabited

def colorData (p a b : Nat) : ColorData :=
  let (free,m) := representativeMatching p
  let s := ((Endgame.blocked m a (126 ^^^ a)).map (· >>> 7)).toArray
  let t := ((Endgame.blocked m b (126 ^^^ b)).map (· >>> 7)).toArray
  ⟨free,m,s,t,(s ++ t).toList.eraseDups.toArray⟩

def colors (ds : Array Nat) := Id.run do
  let st := starts ds
  let used := ds.foldl (fun u p => u ||| bit (p/22) ||| bit (p%22)) 0
  let cs := ds ++ (((ran 21).filter (fun i => !used.testBit i)).map (fun i => 22*i+21))
  return cs.map (fun c => colorData c splits[st[0]!]! splits[st[1]!]!)

def cellsOf (coords : Array Nat) := (ran 512).map fun m =>
  coords.zipIdx.foldl (fun s (v,j) => if m.testBit v then s ||| bit j else s) 0

def placements (n : Nat) := (ran 9).flatMap fun z =>
  ((ran 9).filter (· != z)).flatMap fun w => if n == 2 then #[#[z,w]] else
    ((ran 9).filter (fun v => v != z && v != w)).map (fun v => #[z,w,v])

def namedPairs (n : Nat) := (ran n).flatMap (fun i =>
    ((ran n).filter (i < ·)).map (fun j => (i,j)))

def row (c : ColorData) (p bins : Array Nat) := Id.run do
  let n := p.size
  let mut features := #[]
  for (v,j) in p.zipIdx do
    if let some i := c.free[v]? then features := features.push (7*j+i)
  let pairs := namedPairs n
  for ((i,j),h) in pairs.zipIdx do
    if c.matching.contains (bit (7+p[i]!) ||| bit (7+p[j]!)) then
      features := features.push (7*n+h)
  let offset := 7*n+pairs.size
  for (ts,i) in #[c.s,c.t,c.together].zipIdx do
    features := features ++ ts.map (fun t => offset+i*bit n+bins[t]!)
  return features

structure Price where
  weights : Array Int
  threshold : Int
deriving Inhabited

def dotIndices (v : Array Int) (r : Array Nat) := r.foldl (fun s j => s+v[j]!) 0

def prepare (n : Nat) (cs : Array ColorData) (rules : Array (Array Int)) := Id.run do
  let pos := (placements n).map fun p => (p,cellsOf p)
  let rows := cs.map (fun c => pos.map (fun (p,bins) => row c p bins))
  let cap := 7*n+(namedPairs n).size
  let mut out : Array Price := #[]
  for v in rules do
    if v.size == cap+3*bit n && (v.extract cap v.size).all (· ≤ 0) then
      let low := rows.foldl (fun s rs => s + rs.foldl
        (fun m r => min m (dotIndices v r)) (dotIndices v rs[0]!)) 0
      out := out.push ⟨v.extract cap v.size,low-(v.extract 0 cap).foldl (·+·) 0⟩
  return out

def screen (n : Nat) (bins : Array Nat) (targets : Array (Array Nat)) (rules : Array Price) :=
  let features := targets.zipIdx.flatMap fun (ts,i) => ts.map fun t => i*bit n+bins[t]!
  rules.any (fun r => dotIndices r.weights features < r.threshold)

def residual (cs : Array ColorData) (r₂ r₃ : Array (Array Int)) (exact : Array (Array Nat)) :=
  Id.run do
    let checked := exact.flatMap versions
    let two := prepare 2 cs r₂
    let three := prepare 3 cs r₃
    let one := cellsOf #[0,1]
    let extras := ((ran 9).filter (2 ≤ ·)).map (fun j => cellsOf #[0,1,j])
    for p in orders do
      if !checked.contains p then
        let b := second p
        let ts := #[first,b,(first ++ b).toList.eraseDups.toArray]
        if !screen 2 one ts two && !extras.any (fun v => screen 3 v ts three) then return false
    return true

end WildPairedPrices
