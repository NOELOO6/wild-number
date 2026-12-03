import FrameOrbits40
namespace WildJointBlockers
open WildTwoCenters WildFrameOrbits

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def priceText := include_str "two-centers-prices.txt"
def prices : Array (Array Int) := (priceText.trim.splitOn "\n").toArray.map
  (fun line => (line.splitOn " ").toArray.map String.toInt!)

/-- Counts on the four cells: neither center, just the first, just the second,
    or both. The input consists of exterior triples with labels 0 through 8. -/
def cells (ts : List Nat) (z w : Nat) := ts.foldl (fun v t =>
  let j := (if t.testBit z then 1 else 0) + (if t.testBit w then 2 else 0)
  v.modify j (·+1)) (Array.replicate 4 0)

def catalogue (id : Nat) := Score40.blockers[id]!.toList

def cases := #[(88,0),(68,3),(68,4)]
def demands := (cases.flatMap fun (a,z) => cases.map fun (b,w) =>
  let s := cells (catalogue a) 8 z
  let t := cells (catalogue b) w 8
  s ++ t ++ (ran 4).map (fun h => max s[h]! t[h]!))

theorem catalogue_cells :
    (ran 8).all (fun z =>
      cells (catalogue 88) 8 z == cells (catalogue 88) 8 0 &&
      (z < 3 || cells (catalogue 68) 8 z == cells (catalogue 68) 8 3 ||
        cells (catalogue 68) 8 z == cells (catalogue 68) 8 4)) = true ∧
    (#[4,5,6,7] : Array Nat).all (fun v =>
        ((catalogue 68).filter (fun t => t.testBit v)).length == 14) = true := by native_decide

structure LocalRow where
  z : Nat
  w : Nat
  together : Bool
  counts : Array Nat
deriving Inhabited

def options (p a b : Nat) : Array LocalRow := Id.run do
  let (free,m) := representativeMatching p
  let s := (Endgame.blocked m a (126 ^^^ a)).map (· >>> 7)
  let t := (Endgame.blocked m b (126 ^^^ b)).map (· >>> 7)
  let u := (s ++ t).eraseDups
  let mut out := #[]
  for z in [:9] do
    for w in [:9] do
      if z != w then
        let r := free[z]?.getD 7
        let q := free[w]?.getD 7
        let zw := m.contains (bit (7+z) ||| bit (7+w))
        out := out.push ⟨r,q,zw,cells s z w ++ cells t z w ++ cells u z w⟩
  return out

def cost (v : Array Int) (r : LocalRow) : Int :=
  (if r.z < 7 then v[r.z]! else 0) + (if r.w < 7 then v[7+r.w]! else 0) +
  (if r.together then v[14]! else 0) +
  (ran 12).foldl (fun s j => s+v[15+j]!*(r.counts[j]! : Int)) 0

def total (v : Array Int) (req : Array Nat) :=
  ((v.extract 0 15).foldl (·+·) 0) +
  (ran 12).foldl (fun s j => s+v[15+j]!*(req[j]! : Int)) 0

def verify (ds : Array Nat) (k : Nat) : Bool := Id.run do
  let st := starts ds
  if st.size != 2 then return false
  let used := ds.foldl (fun u p => u ||| bit (p/22) ||| bit (p%22)) 0
  let cs := ds ++ (((ran 21).filter (fun i => !used.testBit i)).map (fun i => 22*i+21))
  let opts := cs.map (fun c => options c splits[st[0]!]! splits[st[1]!]!)
  if !opts.all (fun rs => rs.size == 72) then return false
  let mut gone := Array.replicate 9 false
  for row in prices do
    if row[0]! == (k : Int) then
      let v := row.extract 1 row.size
      if v.size != 27 || !(v.extract 15 27).all (· ≤ 0) then return false
      let lower := opts.foldl (fun s rs => s + rs.foldl (fun m r => min m (cost v r)) (cost v rs[0]!)) 0
      for h in [:8] do
        if total v demands[h]! < lower then gone := gone.set! h true
      -- In the last case the union has at most eight triples avoiding both centers.
      if total v (demands[8]!.set! 8 9) < lower then gone := gone.set! 8 true
  return gone.all id

theorem exclusions : representatives.zipIdx.all (fun (ds,k) => verify ds k) = true := by native_decide
#print axioms exclusions
end WildJointBlockers
