import ExteriorWeights15

namespace OneSided15
open Endgame
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def numericRows (s : String) : List (Array Int) :=
  ((s.splitOn "\n").filter (· != "")).map fun line =>
    ((line.splitOn " ").map String.toInt!).toArray

def rootSafe (m : Teams.Matching) : Bool :=
  decide ((m.filter (fun e => (e &&& zone) == e)).length ≤ 2) &&
    !closedAt m (1 ||| ordinaryA) && !closedAt m (1 ||| ordinaryB)

def marks (base : Bool) (m : Teams.Matching) := triples.filter fun t =>
  closedAt m (1 ||| t) || closedAt m (outside ^^^ t) || (!base && closedAt m (ordinaryA ||| t))

structure Coarse where
  tag : Nat
  rule : Rule
  countPrice : Int
  absentPrice : Int
  repeatPrice : Int

def coarse := (numericRows (include_str "one-sided-coarse.txt")).map fun row =>
  Coarse.mk row[0]!.toNat
    ⟨row[1]!.toNat, (row.extract 2 6).map Int.toNat, row[6]!.toNat,
      row[7]!.toNat, row.extract 8 24⟩ row[24]! row[25]! row[26]!

def labelCap (tag : Nat) := [31,42,36,37][tag]?.getD 37

def coarseMatching (c : Coarse) (p : Pairing) : Bool := Id.run do
  let m := edgeSet p
  if !rootSafe m then return true
  let r := c.rule
  let t := marks (c.tag == 0) m
  let n := (m.filter (fun e => (e &&& zone) == e)).length
  let repeated := edgeCounts p 1 1 == 1 && edgeCounts p 1 2 == 1
  let bill := (p.map (fun (x,y) => priceFor r x y)).sum + r.price[15]! +
    c.countPrice*(t.length : Int) + (if n == 0 then c.absentPrice else 0) -
    (if repeated then c.repeatPrice else 0)
  return decide (((r.denominator * weighted r (((1 <<< r.size)-1) <<< 7) t : Nat) : Int) ≤ bill)

def coarseTotal (c : Coarse) :=
  let r := c.rule
  NineOrdinary15.priceTotal r + c.countPrice*(labelCap c.tag : Int) +
    c.absentPrice*(if c.tag == 2 || c.tag == 3 then 2 else 0) -
    (if c.tag == 1 then c.repeatPrice else 0)

theorem coarse_bounds : coarse.all (fun c =>
    c.countPrice ≥ 0 && c.absentPrice ≥ 0 && c.repeatPrice ≥ 0 &&
    (c.tag > 1 || (c.absentPrice == 0 && c.countPrice == 0)) &&
    (rows c.rule.size).all (coarseMatching c) &&
    decide (coarseTotal c < ((c.rule.denominator*(c.rule.limit+1) : Nat) : Int))) = true := by
  native_decide

/-- The zero-subset rows bound the number of labels before the catalogue is used. -/
theorem size_rows : ([0,1] : List Nat).all (fun tag => coarse.any (fun c =>
    c.tag == tag && c.rule.size == 0 && c.rule.w == #[1,1,1,1] &&
    c.rule.limit == labelCap tag && c.countPrice == 0)) = true := by native_decide

/-- Internal edges have five types. Each of the nine exterior vertices has its own label. -/
def orbit (v w : Nat) : Nat :=
  let a := min v w
  let b := max v w
  if b < 7 then
    if a == 0 then (if b ≤ 3 then 0 else 1)
    else if b ≤ 3 then 2 else if a > 3 then 3 else 4
  else if a < 7 then 5 + (if a == 0 then 0 else if a ≤ 3 then 9 else 18) + b - 7
  else 32 + (b-7)*(b-8)/2 + a-7

def signatures : List Nat := [0,1,8,64,72,512,513,576,4096,4097,4104,4160,4608,8192]

structure Price where
  tag : Nat
  edge : Array Int
  label : Int
  absent : Int
  signature : Array Int
  weight : Array Nat

def readPrices (s : String) := (numericRows s).map fun r =>
  Price.mk r[0]!.toNat (r.extract 1 69) r[69]! r[70]! (r.extract 71 85)
    ((r.extract 85 169).map Int.toNat)

def prices := readPrices (include_str "one-sided-individual.txt")

def indices := ExteriorWeights15.indices

def fastMarks (p : Pairing) : List Nat :=
  let yy := p.filterMap (fun (a,b) =>
    if a≥7 && b≥7 then some ((1 <<< (a-7)) ||| (1 <<< (b-7))) else none)
  let mate := ExteriorWeights15.partnersOf p 1 >>> 7
  let rooted := if mate == 0 then [] else yy.map (fun e => e ||| mate)
  let complement := if yy.length == 3 then [511 ^^^ yy.foldl (· ||| ·) 0] else []
  (rooted ++ complement ++ ExteriorWeights15.across p ordinaryA yy).eraseDups

theorem fast_marks_check : (rows 0).all (fun p => !(rootSafe (edgeSet p)) ||
    (fastMarks p).mergeSort == ((marks false (edgeSet p)).map (· >>> 7)).mergeSort) = true := by
  native_decide

def matchingTest (rules : List Price) (p : Pairing) : Bool := Id.run do
  if !rootSafe (edgeSet p) then return true
  let es := p.map fun (a,b) => orbit a b
  let sig := (es.filter (· < 5)).foldl (fun v i => v + (1 <<< (3*i))) 0
  let k := signatures.idxOf sig
  if k == signatures.length then return false
  let ts := (fastMarks p).map (fun t => indices[t]!)
  return rules.all fun r =>
    let bill := (es.map (fun i => r.edge[i]!)).sum + r.signature[k]! +
      r.label*(ts.length : Int) + (if sig == 0 then r.absent else 0)
    decide ((((ts.map (fun t => r.weight[t]!)).sum : Nat) : Int) ≤ bill)

theorem individual_bounds :
    ExteriorWeights15.walk (matchingTest prices) 8 ExteriorWeights15.startingOrder [] = true := by
  native_decide

/-- In the exceptional 37-label case a and k determine all fourteen signature counts. -/
def multiplicity (a k sig : Nat) : Nat :=
  match sig with
  | 0 => 2
  | 4097 | 4104 => a
  | 513 | 72 => 3-a
  | 576 => k
  | 8192 => 2-k
  | 64 | 512 => a-k
  | 4096 => 5-2*(a-k)
  | _ => 0

def individualExcludes (tag a k : Nat) (b : Array Nat) (r : Price) : Bool := Id.run do
  if r.tag != tag then return false
  let base := (edges.map (fun (v,w) => r.edge[orbit v w]!)).sum
  let budget := if tag ≥ 4 then
      base + (signatures.zipIdx.map (fun (s,i) => (multiplicity a k s : Int)*r.signature[i]!)).sum
    else base+r.label*(labelCap tag : Int)+2*r.absent
  let loss : Nat := (b.toList.map (fun t => r.weight[indices[t]!]!)).sum
  return decide (budget < (loss : Int))

def coarseExcludes (tag : Nat) (b : Array Nat) (c : Coarse) := c.tag == tag &&
  (List.range 512).any fun s => number s == c.rule.size &&
    decide (c.rule.limit + (if tag == 0 then 6*c.rule.w.foldl max 0 else 0) <
      (b.toList.map (fun t => c.rule.w[number (t &&& s)]!)).sum)

def histograms := (List.range 4).flatMap (fun a =>
  ((List.range 3).filter (fun k => k ≤ a && a ≤ k+2)).map (fun k => (a,k)))

def excludes (tag : Nat) (b : Array Nat) : Bool :=
  b.size > labelCap tag + (if tag == 0 then 6 else 0) ||
  coarse.any (coarseExcludes tag b) ||
  (tag ≥ 2 && prices.any (individualExcludes tag 0 0 b)) ||
  (tag == 3 && histograms.all (fun (a,k) => prices.any (individualExcludes (4+3*a+k) a k b)))

theorem price_signs : prices.all (fun r =>
    if r.tag ≥ 4 then r.label == 0 && r.absent == 0
    else r.label ≥ 0 && r.absent ≥ 0 && r.signature.all (· == 0)) = true := by native_decide

theorem catalogue_bounds : (List.range 4).all (fun tag =>
    BlockCatalogue.catalogue.all (excludes tag)) = true := by native_decide

def countTest (p : Pairing) := Id.run do
  let m := edgeSet p
  if !rootSafe m then return true
  let ra := edgeCounts p 0 1
  let rb := edgeCounts p 0 2
  let aa := edgeCounts p 1 1
  let bb := edgeCounts p 2 2
  let ab := edgeCounts p 1 2
  let n := ra+rb+aa+bb+ab
  let h := (ra+rb)*(aa+bb+ab)
  let hb := ra*bb+rb*ab
  return (marks false m).length + 2*aa*ab + bb*ab + hb + h ==
    rb+4*aa+3*bb+2*ab+(if n == 0 then 2 else 0)

theorem one_side_count : (rows 0).all countTest = true := by native_decide

#print axioms coarse_bounds
#print axioms individual_bounds
#print axioms catalogue_bounds
#print axioms one_side_count
end OneSided15
