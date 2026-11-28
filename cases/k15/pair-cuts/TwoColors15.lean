import ExteriorWeights15
import ProtectedCuts15

namespace TwoColors15
open Endgame ExteriorWeights15
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- Each designated color pays the same bonus in a subset-weight rule. -/
def coarse : List (Rule × Int) := [
  (⟨0,#[1,1,1,1],43,2,#[0,-1,-1,0,0,5,-1,0,0,5,0,0,0,0,0,4]⟩,6),
  (⟨1,#[1,0,0,0],33,2,#[0,-1,-1,0,0,4,-1,-1,0,4,-1,0,0,0,0,4]⟩,2),
  (⟨1,#[0,1,0,0],27,1,#[0,0,0,1,0,2,0,2,0,3,1,0,0,0,0,0]⟩,1),
  (⟨1,#[1,2,0,0],66,2,#[0,-1,-1,2,0,11,-1,2,0,7,6,0,0,0,0,4]⟩,4),
  (⟨1,#[2,1,0,0],75,1,#[0,-1,-1,0,0,5,-1,-1,0,5,-1,0,0,0,0,4]⟩,3),
  (⟨1,#[2,3,0,0],106,1,#[0,-1,-1,1,0,8,-1,1,0,8,1,0,0,0,0,4]⟩,3),
  (⟨2,#[0,1,0,0],30,1,#[0,0,0,1,0,2,0,1,0,2,1,0,0,0,0,0]⟩,2),
  (⟨2,#[3,2,0,0],106,2,#[0,-2,-2,0,0,12,-3,-2,0,12,-2,0,0,0,0,12]⟩,12),
  (⟨2,#[0,1,1,0],36,1,#[0,0,0,1,0,3,0,1,0,3,1,0,0,0,0,0]⟩,2),
  (⟨2,#[0,1,2,0],42,1,#[0,0,0,1,0,4,0,1,0,4,1,0,0,0,0,0]⟩,2),
  (⟨2,#[1,2,2,0],75,2,#[0,-1,-1,2,0,11,-1,2,0,11,2,0,0,0,0,4]⟩,6),
  (⟨2,#[1,2,3,0],81,2,#[0,-1,-1,2,0,13,-1,2,0,13,2,0,1,0,0,4]⟩,5),
  (⟨3,#[0,1,2,3],57,1,#[0,0,0,1,0,5,0,1,0,5,1,0,0,0,0,0]⟩,3),
  (⟨3,#[3,2,0,0],92,1,#[0,-2,-2,-1,0,5,-2,-1,0,5,-1,0,0,0,0,7]⟩,4),
  (⟨4,#[0,0,1,1],32,7,#[0,-3,-3,0,0,13,-2,1,0,13,1,0,0,0,0,10]⟩,6),
  (⟨4,#[1,0,2,2],71,6,#[0,-3,-3,2,0,27,-1,4,0,27,4,0,2,0,0,8]⟩,30)]

theorem coarse_bounds : coarse.all (fun (r,b) =>
    (rows r.size).all (ProtectedCuts15.test r b) &&
    decide (NineOrdinary15.priceTotal r + 2*b < ((r.denominator*(r.limit+1) : Nat) : Int))) = true := by
  native_decide

def readRows (s : String) : List (List String) :=
  ((s.splitOn "\n").filter (· != "")).map (fun l => l.splitOn " ")

def prices : Array Price := ((readRows (include_str "two-color-prices.txt")).map fun row =>
  ⟨((row.take 57).map String.toInt!).toArray, ((row.drop 57).map String.toNat!).toArray⟩).toArray

def matchingTest (p : Pairing) : Bool := Id.run do
  let es := p.map (fun (a,b) => orbit a b)
  if (es.filter (· < 3)).length > 2 then return true
  let mate := partnersOf p 1
  let named := mate == 128 || mate == 256
  if named && es.count 2 > 1 then return true
  let yy := p.filterMap (fun (a,b) =>
    if a≥7 && b≥7 then some ((1 <<< (a-7)) ||| (1 <<< (b-7))) else none)
  let extra := if named then yy.map (fun e => e ||| (mate >>> 7)) else []
  let ix := (((ordinaryMarks p yy ++ extra).eraseDups).map (fun t => indices[t]!))
  for h in [:prices.size] do
    -- Row zero distinguishes the first root mate. All other rows allow either order.
    if !(h == 0 && mate == 128 && es.count 1 == 2) then
      let r := prices.getD h ⟨#[], #[]⟩
      let bill : Int := (ix.foldl (fun s i => s+r.weight[i]!) 0 : Nat)
      if bill > es.foldl (fun s i => s+r.edge[i]!) 0 then return false
  return true

theorem matching_bounds : walk matchingTest 8 startingOrder [] = true := by native_decide

def assignments := (List.range 9).flatMap fun a =>
  ((List.range 9).filter (· != a)).map (fun b => (a,b))

def placement (blocker : Array Nat) (a b code : Nat) : Bool := Id.run do
  let h := code % 128
  if h ≥ prices.size then return false
  let perm := (List.range 9).map (fun i => ((code / 128) >>> (4*i)) % 16)
  if perm.mergeSort != List.range 9 then return false
  if !((perm[a]! == 0 && perm[b]! == 1) ||
      (h != 0 && perm[a]! == 1 && perm[b]! == 0)) then return false
  let r := prices.getD h ⟨#[], #[]⟩
  let image := fun (t : Nat) => (List.range 9).foldl (fun s i =>
    if t.testBit i then s ||| (1 <<< perm[i]!) else s) 0
  let bill : Nat := blocker.foldl (fun s t => s+r.weight[indices[image t]!]!) 0
  return decide (total r < (bill : Int))

def checkBlocker (b : Array Nat) (w : List Nat) : Bool :=
  match w with
  | [c] =>
    match coarse[c/512]? with
    | none => false
    | some (r,_) =>
      number (c%512) == r.size &&
        decide (r.limit < (b.toList.map (fun t => r.w[number (t &&& (c%512))]!)).sum)
  | _ => w.length == assignments.length &&
    (assignments.zip w).all (fun ((a,v),code) => placement b a v code)

def witnesses := (readRows (include_str "two-color-witnesses.txt")).map (List.map String.toNat!)

theorem all_placements : witnesses.length = BlockCatalogue.catalogue.size ∧
    (BlockCatalogue.catalogue.toList.zip witnesses).all (fun (b,w) => checkBlocker b w) = true := by
  native_decide

/-- Lists of at most two disjoint matching edges on the six ordinary starting points. -/
def shortMatchings : List (List Nat) :=
  let es := ((List.range 64).filter (fun e => number e == 2))
  [[]] ++ es.map (fun e => [e]) ++ es.flatMap (fun e =>
    ((es.filter (fun f => e < f && (e &&& f) == 0)).map (fun f => [e,f])))

def works (a b : List Nat) (s : Nat) : Bool :=
  let crosses := fun (m : List Nat) => (m.filter (fun e => (e &&& s) != 0 && (e &&& s) != e)).length
  let u := crosses a
  let v := crosses b
  decide (u ≤ 1 ∧ v ≤ 1 ∧ (a.length-u ≤ 1 ∨ b.length-v ≤ 1))

theorem at_least_two_splits : shortMatchings.all (fun a => shortMatchings.all (fun b =>
    a.any (fun e => b.contains e) ||
    decide (2 ≤ ((List.range 64).filter (fun s =>
      s.testBit 0 && number s == 3 && works a b s)).length))) = true := by native_decide

#print axioms coarse_bounds
#print axioms matching_bounds
#print axioms all_placements
#print axioms at_least_two_splits
end TwoColors15
