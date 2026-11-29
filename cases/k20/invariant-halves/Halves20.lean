import Std

namespace WildHalves20
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def bit (i : Nat) := 1 <<< i
def points := List.range 10
def pop (m : Nat) := points.countP (fun i => m.testBit i)
abbrev Matching := List (Nat × Nat)

def matchings : Nat → List Nat → List Matching
  | k+1, x :: xs => xs.flatMap fun y => (matchings k (xs.erase y)).map ((x,y) :: ·)
  | _, _ => [[]]

def allMatchings := matchings 5 points
def edgeSet (e : Nat × Nat) := bit e.1 ||| bit e.2
def twos (m : Matching) := m.map edgeSet
def fours (m : Matching) := m.zipIdx.flatMap fun (e,i) =>
  (m.take i).map fun d => edgeSet e ||| edgeSet d

def inside (m : Matching) (U : Nat) := m.all fun (x,y) => U.testBit x == U.testBit y

/-- Blocks in order are the singleton, the quadruple, the pure triple, and
    the four triples with two vertices in the first half. -/
def left : Array Nat := #[1,2,0,12,48,192,768]
def right : Array Nat := #[0,7,56,64,128,256,512]
def region (blocks : Array Nat) (v : Nat) := (List.range 7).foldl
  (fun a i => if v.testBit i then a ||| blocks[i]! else a) 0

/-- One representative of each nontrivial cut up to complement. -/
def cutBits (m : Matching) (blocks : Array Nat) := (List.range' 1 63).foldl
  (fun a v => if inside m (region blocks v) then a ||| bit v else a) 0

def internalFailures : Nat :=
  let xs := allMatchings.map (cutBits · left)
  let ys := allMatchings.map (cutBits · right)
  xs.foldl (fun n a => n+ys.countP (fun b => a &&& b != 0)) 0

theorem internal_count : allMatchings.length=945 ∧ internalFailures=57321 := by native_decide

def choose (n r : Nat) := (List.range r).foldl (fun a i => a*(n-i)/(i+1)) 1
def scale := 190512000
def positives := [0,3,4,5,6]
def balancedCuts := positives.zipIdx.flatMap fun (i,k) => (positives.take k).map
  (fun j => bit 1 ||| bit i ||| bit j)
def innerCuts := [2,4,5,6].map (fun j => bit 3 ||| bit j)

structure Signature where
  t : Nat
  rootIn : Bool
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  denominator : Nat
  deriving Inhabited

def signature (T S : Nat) : Signature :=
  let t := pop (region left T)
  let a := pop (region left S)
  let b := pop (region right S)
  let x := pop (region left (T &&& S))
  let y := pop (region right (T &&& S))
  let z := if T.testBit 0 then 1 else 0
  let d := choose 10 t * choose 9 (t-z) * choose (t-z) x * choose (9-t+z) (a-x) *
    choose t y * choose (10-t) (b-y)
  ⟨t,T.testBit 0,a,b,x,y,d⟩

def signatures := balancedCuts.flatMap fun t => innerCuts.map (signature t)

def reference : Matching := [(0,1),(2,3),(4,5),(6,7),(8,9)]

/-- Fix a closed set in the transported second-half matching and sum over
    the possible common cross-color sides and first-half inner-color sides. -/
def weight (U : Nat) (pu : Array Nat) : Nat := Id.run do
  let mut w := 0
  for s in signatures do
    if pu[U]! != s.b then continue
    let asets := (if s.a == 2 then twos reference else fours reference).filter
      (fun K => !(K.testBit 0))
    for Z in [:1024] do
      if pu[Z]! == s.t && Z.testBit 0 == s.rootIn && pu[Z &&& U]! == s.y then
        let count := asets.countP (fun K => pu[Z &&& K]! == s.x)
        w := w+(scale/s.denominator)*count
  return w

def weights : Array Nat :=
  let pu := ((List.range 1024).map pop).toArray
  ((List.range 1024).map (fun u => if pu[u]! == 2 || pu[u]! == 4 then weight u pu else 0)).toArray

def jointScore (w : Array Nat) (m : Matching) :=
  (twos m ++ fours m).foldl (fun n U => n+w[U]!) 0

theorem pair_check :
    signatures.length=40 ∧ signatures.all (fun s => s.denominator>0 && scale%s.denominator==0)=true ∧
    allMatchings.all (fun m => 166284 ≤ jointScore weights m) = true := by native_decide

/-- The ten cross events each overlap a designated inside failure.
    Summing these separate overlaps is valid even when they coincide. -/
theorem charge (n r i x c credit : Nat)
    (unionBound : n+x ≤ i+c) (insideBound : i*33075 ≤ r*(9*2123))
    (crossBound : c*70 ≤ r*(10*3)) (overlap : r*(10*166284) ≤ x*190512000)
    (leftOver : r ≤ n+credit) : 1307*r ≤ 529200*credit := by omega

end WildHalves20
