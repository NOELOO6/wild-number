import Mathlib.Data.Finset.Card

namespace WildPairs16
set_option maxRecDepth 300000
set_option maxHeartbeats 0

def lines (s : String) := (s.splitOn "\n").filter (· != "")
def digits (s : String) := (s.toList.map (fun c => c.toNat-'0'.toNat)).toArray
def numbers (s : String) := (s.splitOn " ").filterMap String.toNat?
def bit (i : Nat) := 1 <<< i
def teams := List.range 8
def patterns := ((lines (include_str "quotients.txt")).map digits).toArray
def designs := ((lines (include_str "designs.txt")).map digits).toArray

def loops (p : Array Nat) := teams.filter (fun i => p[i]! == i)
def pairs (p : Array Nat) := teams.filterMap (fun i => if i < p[i]! then some (i,p[i]!) else none)
def edgeIndex (i j : Nat) := 8*i-i*(i-1)/2+(j-i)
def coordinates (p : Array Nat) := (36+(loops p).length/2) ::
  teams.filterMap (fun i => if i ≤ p[i]! then some (edgeIndex i p[i]!) else none)

def edgeBits (a b : Nat) := bit a ||| bit b
def liftEdges (p : Array Nat) (v : Nat) :=
  (loops p).map (fun i => edgeBits (2*i) (2*i+1)) ++
  (pairs p).zipIdx.flatMap (fun ((i,j),k) => [0,1].map (fun x =>
    edgeBits (2*i+x) (2*j+(x ^^^ ((v >>> k)%2)))))

/-- One lane of sixteen bits per quotient. An orientation supplies an
    independent choice for each exchanged pair of two-point teams. -/
def closedTable : Array Nat := Id.run do
  let mut table := Array.replicate 65536 0
  for (p,i) in patterns.toList.zipIdx do
    for v in [:bit (pairs p).length] do
      let flag := bit (16*i+v)
      let edges := liftEdges p v
      for (a,j) in edges.zipIdx do
        for (b,k) in (edges.take j).zipIdx do
          let both := a ||| b
          table := table.modify both (· ||| flag)
          for c in edges.take k do
            table := table.modify (both ||| c) (· ||| flag)
  return table

def pop16 (x : Nat) :=
  let a := x-((x >>> 1) &&& 21845)
  let b := (a &&& 13107)+((a >>> 2) &&& 13107)
  let c := (b+(b >>> 4)) &&& 3855
  (c+(c >>> 8))%32

def priceRows : Array ByteArray := Id.run do
  let t := closedTable
  let scale := patterns.map (fun p => 16/bit (pairs p).length)
  let mut rows := #[]
  for d in designs do
    let mut blocks := Array.replicate 6 0
    for (g,i) in d.toList.zipIdx do blocks := blocks.modify g (· ||| bit i)
    let mut marked := 0
    for (a,j) in blocks.toList.zipIdx do
      for b in blocks.toList.take j do marked := marked ||| t[a ||| b]!
    let mut row := ByteArray.empty
    for s in scale do
      row := row.push (UInt8.ofNat (s*pop16 (marked%65536)))
      marked := marked >>> 16
    rows := rows.push row
  return rows

def profiles : Array (List Nat × Nat) :=
  #[([14,0,0,0,1],8),([13,0,2,0,0],4),([13,1,0,1,0],2),
    ([13,1,0,1,0],6),([12,2,1,0,0],2),([12,2,1,0,0],4),([11,4,0,0,0],2)]

def zipWeights : List Nat → List (Nat × Nat)
  | a :: w :: rest => (a,w) :: zipWeights rest
  | _ => []

structure Entry where
  profile : Nat
  extra : List Nat
  prices : Array Int
  weights : List (Nat × Nat)
  deriving Inhabited

def entries := (lines (include_str "prices.txt")).filterMap (fun s =>
  match s.splitOn "|" with
  | [tag,pr,w] =>
    let keys := numbers tag
    some (⟨keys.head!,keys.tail,((pr.splitOn " ").filterMap String.toInt?).toArray,
      zipWeights (numbers w)⟩ : Entry)
  | _ => none)

def totalCost (rows : Array ByteArray) (e : Entry) (i : Nat) : Int :=
  e.weights.foldl (fun n (j,w) => n+((rows[j]![i]!.toNat*w : Nat) : Int)) 0

def adequate (coords : Array (List Nat)) (rows : Array ByteArray) (e : Entry) : Bool := Id.run do
  let (hist,rf) := profiles[e.profile]!
  let home := (patterns.findIdx? (fun p => p[0]! == 0 && (loops p).length == rf)).get!
  let pins := home :: e.extra
  let mut cap : Array Int := ((teams.flatMap (fun i => (List.range' i (8-i)).map
    (fun j => if i == j then (1:Int) else 2))) ++ hist.map (fun x => (x:Int))).toArray
  let mut upper : Int := 0
  for i in pins do
    upper := upper+totalCost rows e i
    for k in coords[i]! do cap := cap.modify k (·-1)
  if cap.any (· < 0) || e.prices.size != 41 then return false
  for k in [:41] do upper := upper+cap[k]!*e.prices[k]!
  let mut excess : Int := 0
  for (ks,i) in coords.toList.zipIdx do
    if ks.all (fun k => 0 < cap[k]!) then
      let budget := ks.foldl (fun s k => s+e.prices[k]!) 0
      excess := max excess (totalCost rows e i-budget)
  let den : Int := e.weights.foldl (fun a (_,w) => a+w) 0
  return den>0 && 1000*(upper+(15-(pins.length : Int))*excess) ≤ 999*16*den

def checkAll : Bool :=
  let coords := patterns.map coordinates
  let rows := priceRows
  patterns.size == 764 && designs.size == 3839 && entries.length == 562 &&
  patterns.all (fun p => p.size == 8 && teams.all (fun i => p[i]! < 8 && p[p[i]!]! == i)) &&
  designs.all (fun d => d.size == 16 && d[0]! == 0 && d.toList.count 0 == 1 &&
    (List.range' 1 5).all (fun j => d.toList.count j == 3)) &&
  entries.all (fun e => e.profile < 7 && e.extra.all (· < 764) &&
    e.weights.all (fun (j,w) => j < 3839 && w>0) && adequate coords rows e)

theorem all_price_certificates : checkAll = true := by native_decide

end WildPairs16
