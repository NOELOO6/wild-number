import NineOrdinary15

namespace ExteriorWeights15
open Endgame
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- An edge price is constant under permutations inside each starting triple and
    exchange of the two triples. The nine exterior points have individual labels. -/
structure Price where
  edge : Array Int
  weight : Array Nat

def twoExclusions : Array Price := #[
  ⟨#[1,14,2,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,6,0,0,0,0,0,0,0,0,0,6,0,0,6,6,6,0,0,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩,
  ⟨#[1,14,2,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,6,0,0,0,6,6,0,0,0,0,0,0,0,0,0,6,0,0,0,6,6,0,0,6,0,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩,
  ⟨#[1,14,2,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6],
   #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,6,6,0,0,6,6,6,0,0,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩,
  ⟨#[1,14,2,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,6,6,0,0,0,0,0,0,0,0,0,6,0,0,6,0,6,0,0,6,6,0,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩,
  ⟨#[1,14,2,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   #[0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,6,6,0,0,0,0,0,0,0,0,0,0,0,0,6,6,6,0,0,6,6,6,0,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩]

def orbit (v w : Nat) : Nat :=
  let a := min v w
  let b := max v w
  if b < 7 then
    if a == 0 then 0 else if (a-1)/3 == (b-1)/3 then 1 else 2
  else if a < 7 then (if a == 0 then 3 else 12) + (b-7)
  else 21 + (b-7)*(b-8)/2 + (a-7)

def exteriorTriples := (List.range 512).filter (fun m => number m == 3)

def indices : Array Nat := exteriorTriples.zipIdx.foldl
  (fun a p => a.set! p.1 p.2) (Array.replicate 512 84)

/-- Unused exterior points have distinct types. Unused points of A, and
    separately unused points of B, are interchangeable. -/
def pointType (v : Nat) : Nat :=
  if v == 0 then 0 else if v ≤ 3 then 1 else if v ≤ 6 then 2 else v

def representatives (xs : List Nat) : List Nat :=
  ((xs.map pointType).eraseDups).filterMap (fun k => xs.find? (fun v => pointType v == k))

def walk (test : Pairing → Bool) : Nat → List Nat → Pairing → Bool
  | 0, [], p => test p
  | k+1, x::xs, p => (representatives xs).all (fun y => walk test k (xs.erase y) ((x,y)::p))
  | _, _, _ => false

def startingOrder := (List.range 9).map (·+7) ++ List.range 7

def total (r : Price) : Int := (edges.map (fun (v,w) => r.edge[orbit v w]!)).sum

/-- Compute the image of a starting block under the matching. -/
def partnersOf (p : Pairing) (mask : Nat) : Nat := p.foldl (fun acc (v,w) =>
  (acc ||| (if mask.testBit v then 1 <<< w else 0)) |||
    (if mask.testBit w then 1 <<< v else 0)) 0

def across (p : Pairing) (mask : Nat) (yy : List Nat) : List Nat :=
  let partners := partnersOf p mask
  let exterior := partners >>> 7
  if (partners &&& 127 &&& mask) != (partners &&& 127) then []
  else if number exterior == 3 then [exterior]
  else yy.map (fun edge => edge ||| exterior)

def ordinaryMarks (p : Pairing) (yy : List Nat) : List Nat :=
  ((across p ordinaryA yy ++ across p ordinaryB yy) ++
    (if yy.length == 3 then [511 ^^^ yy.foldl (· ||| ·) 0] else [])).eraseDups

def matchingTest (p : Pairing) : Bool := Id.run do
  if (p.filter (fun (a,b) => a<7 && b<7)).length > 2 then return true
  let yy := p.filterMap (fun (a,b) =>
    if a≥7 && b≥7 then some ((1 <<< (a-7)) ||| (1 <<< (b-7))) else none)
  let marked := (ordinaryMarks p yy).map (fun x => indices[x]!)
  let es := p.map (fun (a,b) => orbit a b)
  return twoExclusions.all (fun r =>
    decide ((((marked.map (fun i => r.weight[i]!)).sum : Nat) : Int) ≤
      (es.map (fun i => r.edge[i]!)).sum))

theorem individual_matching_prices : walk matchingTest 8 startingOrder [] = true := by native_decide

def coarseExcludes (b : Array Nat) (r : Rule) : Bool :=
  (List.range 512).any fun s => number s == r.size &&
    decide (r.limit + 2*r.w.foldl max 0 < (b.toList.map (fun t => r.w[number (t &&& s)]!)).sum)

def localExcludes (b : Array Nat) (r : Price) : Bool :=
  let bill : Nat := (b.toList.map (fun t => r.weight[indices[t]!]!)).sum
  decide (total r + (2*r.weight.foldl max 0 : Nat) < (bill : Int))

def excludes (b : Array Nat) : Bool :=
  NineOrdinary15.rules.any (coarseExcludes b) || twoExclusions.any (localExcludes b)

theorem excludes_two_additions :
    (BlockCatalogue.catalogue.filter (fun b => b.size ≤ 39)).all excludes = true := by native_decide

#print axioms individual_matching_prices
#print axioms excludes_two_additions
end ExteriorWeights15
