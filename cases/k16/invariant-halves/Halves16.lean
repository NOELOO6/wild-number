import Std

namespace WildHalves16
set_option maxRecDepth 50000
set_option maxHeartbeats 0

abbrev Edge := Nat × Nat
abbrev Matching := List Edge

def bit (v : Nat) := 1 <<< v
def points := List.range 8

def matchings : Nat → List Nat → List Matching
  | k+1, x :: xs => xs.flatMap fun y => (matchings k (xs.erase y)).map ((x,y) :: ·)
  | _, _ => [[]]

def full := matchings 4 points
def edgeMask (m : Matching) := m.foldl (fun v e => v ||| bit (e.2*(e.2-1)/2+e.1)) 0
def respects (m : Matching) (S : Nat) := m.all fun (x,y) => (S.testBit x) == (S.testBit y)

/-- Every relevant cut is the union of two blocks, including the possibility
    that one is the singleton. Restrict these fifteen cuts to a given half. -/
def sides (blocks : List Nat) := (List.range 6).flatMap fun j =>
  (List.range j).map fun i => blocks[i]! ||| blocks[j]!

def closedBits (m : Matching) (cuts : List Nat) := cuts.zipIdx.foldl
  (fun bits (v,i) => if respects m v then bits ||| bit i else bits) 0

def right := sides [0,7,24,32,64,128]
def designs := (points.erase 0).flatMap fun s =>
  (matchings 3 ((points.erase 0).erase s)).map fun p =>
    sides ([1,0,bit s] ++ p.map (fun (x,y) => bit x ||| bit y))

/-- For each prescribed first-half matching, count second-half matchings that
    close at least one of its cuts. All 105 second-half matchings are uniform. -/
def prices : List (Array Nat) :=
  let second := full.map (fun m => closedBits m right)
  designs.map fun cuts => (full.map fun m =>
    let first := closedBits m cuts
    second.countP (fun other => first &&& other != 0)).toArray

/-- Order the seven colors by the vertex matched to zero. Each next matching
    must avoid all previously used edges. -/
def extend (allMasks : Array Nat) (states : List (Nat × List Nat))
    (options : List Nat) := states.flatMap fun (used,chosen) =>
  options.filterMap fun i =>
    let take := allMasks[i]!
    if take &&& used == 0 then some (used ||| take,i :: chosen) else none

def families : List (List Nat) := Id.run do
  let masks := (full.map edgeMask).toArray
  let mut states := [(0,[])]
  for y in points.erase 0 do
    let options := full.zipIdx.filterMap (fun (m,i) => if m.contains (0,y) then some i else none)
    states := extend masks states options
  return states.map Prod.snd

def accepts (costs : List (Array Nat)) (coloring : List Nat) : Bool :=
  costs.any fun row => coloring.foldl (fun n i => n+row[i]!) 0 ≤ 42

theorem internal_check :
    full.length = 105 ∧ designs.length = 105 ∧ families.length = 6240 ∧
    families.all (accepts prices) = true := by native_decide

theorem choose_design (f : List Nat) (hf : f ∈ families) :
    ∃ p ∈ prices, f.foldl (fun n i => n+p[i]!) 0 ≤ 42 := by
  have h := List.all_eq_true.mp internal_check.2.2.2 f hf
  simpa [accepts, List.any_eq_true] using h

/-- Each first-half design gives 28 choices of the two visitors and 120
    injections into the remaining six points. At most eight visitor pairs
    spoil the singleton cut. At most two colors each forbid one of six
    choices at a prescribed position for every remaining pair. -/
theorem winning_count (crossGood internalBad good : Nat)
    (hx : (28-8)*(120-2*20) ≤ crossGood) (hi : internalBad ≤ 3360*42/105)
    (charge : crossGood ≤ good+internalBad) : 256 ≤ good := by omega

end WildHalves16
