import PairedPriceCheck
namespace WildPairedExact
open WildPairedPrices WildTwoCenters WildFrameOrbits
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def tri := (ran 512).filter fun t => (BlockCatalogue.points t).size == 3
def ids := (ran 512).map (fun t => tri.toList.idxOf t)
def pairs := (ran 9).flatMap (fun i => ((ran 9).filter (i < ·)).map (fun j => bit i ||| bit j))
def pairId := (ran 512).map (fun t => pairs.toList.idxOf t)
def triplePoints := tri.map BlockCatalogue.points

def pairRest (r : List Nat) : Nat → Array (Array Nat)
  | 0 => if r.isEmpty then #[#[]] else #[]
  | n+1 => match r with
    | [] => #[]
    | a::xs => xs.toArray.flatMap fun b =>
      (pairRest (xs.erase b) n).map (fun vs => #[a,b] ++ vs)

def extensions (r : List Nat) : Nat → Array (Array Nat)
  | 0 => pairRest r (r.length/2)
  | n+1 => r.toArray.flatMap (fun a =>
      (extensions (r.erase a) n).map (fun vs => #[a] ++ vs))

structure Placement where
  vertices : Array Nat
  extEdges : Array Nat
  images : ByteArray
deriving Inhabited

def placementsOf (n : Nat) := (extensions (List.range 9) n).map fun vs =>
  let es := (ran ((9-n)/2)).map (fun j => pairId[bit vs[n+2*j]! ||| bit vs[n+2*j+1]!]!)
  let ts := triplePoints.map fun v =>
    (ids[bit vs[v[0]!]! ||| bit vs[v[1]!]! ||| bit vs[v[2]!]!]!).toUInt8
  (⟨vs,es,ByteArray.mk ts⟩ : Placement)

def three := placementsOf 3
def five := placementsOf 5

structure MarkPrice where
  missing : Nat
  value : Int
deriving Inhabited

def markTable (blocker : Array Nat) (weights : Array Int) : Array MarkPrice :=
  let b := blocker.toList.mergeSort (· ≤ ·)
  tri.map fun t =>
    match weights[b.idxOf t]? with
    | none => ⟨1,0⟩
    | some v => ⟨0,v⟩

def score (indices : Array Nat) (p : Placement) (lookup : Array MarkPrice) := Id.run do
  let mut missing := 0
  let mut value : Int := 0
  for i in indices do
    let m := lookup[(p.images[i]!).toNat]!
    missing := missing+m.missing
    value := value+m.value
  return (missing,value)

def verifyColor (c : ColorData) (s t : Array MarkPrice) (v : Array Int) (lo slack : Nat) :
    Bool × Option Int := Id.run do
  let a := c.s.map (fun x => ids[x]!)
  let b := c.t.map (fun x => ids[x]!)
  if c.free.size != 3 && c.free.size != 5 then return (false,none)
  let placements := if c.free.size == 3 then three else five
  let mut best : Option Int := none
  for p in placements do
    let (ma,va) := score a p s
    let (mb,vb) := score b p t
    if ma+mb < lo then return (false,none)
    if ma ≤ 2 && mb ≤ 2 && ma+mb ≤ slack then
      let mut value := va+vb
      for i in [:c.free.size] do
        value := value + v[9*c.free[i]!+p.vertices[i]!]!
      for e in p.extEdges do value := value+v[63+e]!
      best := some (min value (best.getD value))
  return (true,best)

def verifyExact (cs : Array ColorData) (data : Array Int) : Bool := Id.run do
  if data.size != 197 then return false
  let p := (data.extract 0 7).map Int.toNat
  if p.toList.mergeSort (· ≤ ·) != labels.toList then return false
  let bounds := (data.extract 7 22).map Int.toNat
  let full := bounds.foldl (·+·) 0
  let v := data.extract 22 data.size
  if !(v.extract 99 v.size).all (· ≤ 0) then return false
  let s := markTable first (v.extract 99 137)
  let t := markTable (second p) (v.extract 137 175)
  let mut forced := false
  let mut low : Int := 0
  for (c,i) in cs.zipIdx do
    let (ok,val) := verifyColor c s t v bounds[i]! (4+bounds[i]!-full)
    if !ok then return false
    match val with
    | none => forced := true
    | some b => low := low+b
  return forced || full > 4 || low > v.foldl (·+·) 0

def lines (s : String) : Array (Array Int) :=
  ((s.trim.splitOn "\n").filter (· != "")).toArray.map (fun l =>
    (l.splitOn " ").toArray.map String.toInt!)

def verifyFrame (k : Nat) (r₂ r₃ exact : Array (Array Int)) :=
  let cs := colors representatives[k]!
  k < representatives.size && cs.size == 15 &&
  exact.all (verifyExact cs) &&
  residual cs r₂ r₃ (exact.map (fun r => (r.extract 0 7).map Int.toNat))

end WildPairedExact
