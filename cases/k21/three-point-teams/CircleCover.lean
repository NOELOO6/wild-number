import Std

namespace WildTeams.Seven
set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev Edge := Nat × Nat
def vertices := List.range 7
def bit (i : Nat) := 1 <<< i
def span (e : Edge) := bit e.1 ||| bit e.2

def orderings : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, xs => xs.flatMap fun x => (orderings k (xs.erase x)).map (x :: ·)

def matchings : Nat → List Nat → List (List Edge)
  | k+1, x :: xs => xs.flatMap fun y => (matchings k (xs.erase y)).map ((x,y) :: ·)
  | _, _ => [[]]

/-- For each possible side, tabulate its image under this cycle. -/
def images (order : List Nat) : Array Nat := Id.run do
  let mut next := Array.replicate 7 0
  for i in vertices do
    next := next.set! order[i]! order[(i+1)%7]!
  return ((List.range 128).map fun s => vertices.foldl (fun m i =>
    if s &&& bit i != 0 then m ||| bit next[i]! else m) 0).toArray

def circles := ((orderings 6 (vertices.erase 0)).filter
  (fun t => t[0]! < t[5]!)).map (fun t => images (0 :: t))

structure Pattern where
  triple : Bool
  edges : Nat
  bad : Nat
  deriving Inhabited

def pattern (fixed : Nat) (active : List Edge) (cycles : List (Array Nat)) : Pattern := Id.run do
  let tests := active.flatMap fun e => (active.erase e).flatMap fun f =>
    [(span e, span f), (span e ||| bit fixed, span f ||| bit fixed)]
  let mut bad := 0
  for (p,i) in cycles.zipIdx do
    if tests.any (fun (a,b) => p[a]! == b) then bad := bad ||| bit i
  let edges := active.foldl (fun m e => m ||| bit (7*e.1+e.2)) 0
  return ⟨active.length == 3, edges, bad⟩

def patterns : List Pattern :=
  let cycles := circles
  vertices.flatMap fun h => (matchings 3 (vertices.erase h)).flatMap fun m =>
    ((m.map (fun e => m.erase e)) ++ [m]).map (fun a => pattern h a cycles)

/-- Count bits in a 360-bit integer. First sum pairs of bits, then pairs of
nibbles and bytes. Multiplication adds the 16-bit lanes, whose total is ≤360. -/
def lanes (width value : Nat) := value * ((1 <<< (width*((360+width-1)/width))) - 1) /
  ((1 <<< width) - 1)
def bitCount (x : Nat) :=
  let a := x - ((x >>> 1) &&& lanes 2 1)
  let b := (a &&& lanes 4 3) + ((a >>> 2) &&& lanes 4 3)
  let c := (b + (b >>> 4)) &&& lanes 8 15
  let d := (c + (c >>> 8)) &&& lanes 16 255
  ((d * lanes 16 1) >>> (16*22)) % 65536

abbrev Scored := Nat × Pattern
def ranked (rows : List Scored) := rows.mergeSort (fun x y => x.1 ≥ y.1)
def total (rows : List Scored) := rows.foldl (fun n x => n+x.1) 0
def leastBit (x : Nat) := x ^^^ (x &&& (x-1))

def pivot (uncovered : Nat) (rows : List Pattern) : Nat := Id.run do
  let mut rest := uncovered
  let mut count := rows.length+1
  let mut chosen := 0
  for _ in [:20] do
    if rest == 0 then break
    let v := leastBit rest
    rest := rest ^^^ v
    let score := rows.countP (fun p => p.bad &&& v != 0)
    if score < count then
      count := score
      chosen := v
      if score == 0 then break
  return chosen

def couldCover : Nat → Nat → List Pattern → Nat → Nat → Bool
  | 0, uncovered, _, _, _ => uncovered == 0
  | fuel+1, uncovered, rows, a, b => Id.run do
    if uncovered == 0 then return true
    let needed := bitCount uncovered
    let mut ds := []
    let mut ts := []
    for p in rows do
      if (if p.triple then b else a) > 0 then
        let gain := bitCount (uncovered &&& p.bad)
        if gain > 0 then
          if p.triple then ts := (gain,p) :: ts else ds := (gain,p) :: ds
    let doubles := ranked ds
    let triples := ranked ts
    let dt := doubles.take a
    let tt := triples.take b
    let upper := total dt + total tt
    if upper < needed then return false
    let keep := fun (ls top : List Scored) => ls.filterMap fun (v,p) =>
      if upper+v ≥ needed+(top.getLast?.map Prod.fst).getD 0 then some p else none
    let choices := keep doubles dt ++ keep triples tt
    let chosen := pivot uncovered choices
    let mut remaining := choices
    for p in choices do
      if p.bad &&& chosen != 0 then
        -- Earlier pivot-hitting choices are excluded in subsequent siblings.
        remaining := remaining.filter (fun q => q.bad != p.bad || q.edges != p.edges)
        let next := remaining.filter (fun q => q.edges &&& p.edges == 0)
        let more := uncovered ^^^ (uncovered &&& p.bad)
        if couldCover fuel more next (if p.triple then a else a-1)
            (if p.triple then b-1 else b) then return true
    return false

def normalized (a b : Nat) :=
  let rows := patterns
  let p := (rows.find? (fun q => q.triple == (b>0))).get!
  let a' := if b == 0 then a-1 else a
  let b' := b-1
  couldCover (a'+b') ((bit 360-1) ^^^ p.bad) (rows.filter (fun q => q.edges &&& p.edges == 0))
    a' b'

theorem pattern_counts : circles.length = 360 ∧ patterns.length = 420 ∧
    patterns.all (fun p => bitCount p.bad == (if p.triple then 168 else 72)) = true := by
  native_decide

theorem no_two_triples : normalized 2 2 = false := by native_decide
theorem no_one_triple : normalized 5 1 = false := by native_decide
theorem no_doubles_cover : normalized 8 0 = false := by native_decide

/-- The total score over all markings is seven times the number of markings.
Every unsuccessful marking costs at least nine. -/
theorem many_markings (good bad : Nat) (partition : good+bad=2187) (cost : 9*bad≤7*2187) :
    486≤good := by omega

#print axioms pattern_counts
#print axioms no_two_triples
#print axioms no_one_triple
#print axioms no_doubles_cover
#print axioms many_markings
end WildTeams.Seven
