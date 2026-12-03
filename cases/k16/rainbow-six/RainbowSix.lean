import Std
namespace RainbowSix
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def ran := Array.range
def bit (i : Nat) := (1 : Nat) <<< i
def pc (n : Nat) := ((ran 7).filter fun i => n.testBit i).size
def pairs (n : Nat) := (ran n).flatMap fun i => ((ran n).filter (i < ·)).map fun j => (i,j)
def pp := pairs 6
def edges := pairs 7
def vertexMask (e : Nat × Nat) := bit e.1 ||| bit e.2
def masks := edges.map vertexMask
def splits := (ran 7).flatMap fun r => ((ran 128).filter fun a =>
  a &&& bit r == 0 && pc a == 3 && a < (127 ^^^ (a ||| bit r))).map fun a => (bit r,a)
-- Contributions use base 16 for h, j, and the number of crossing root doubles.
-- A root and triple paired to themselves are indicated by 4096.
def price (d e r a : Nat) := Id.run do
  let m := d ||| e
  if m &&& r != 0 then
    let u := if d &&& r == 0 then d else e
    let k := pc (m &&& a)
    if k == 0 || k == 3 then return 4096
    return if pc (u &&& a) == 1 then 257 else 1
  return if pc (m &&& a) == 2 then 16 else 0
def tab := splits.map fun (r,a) => masks.flatMap fun d => masks.map fun e => price d e r a
def wins (xs : Array Nat) := tab.any fun t => Id.run do
  let mut v := 0
  for x in xs do v := v + t[x]!
  if v >= 4096 then return false
  let h := v % 16
  let j := v / 16 % 16
  let w := v / 256
  let pay := h + 3*j
  return pay < 4 || (pay == 4 && (xs.size > 6 || w >= 2)) ||
    (h == 2 && j == 1) || (h == 0 && j == 2)

-- A frame assigns a color to each of the 21 edges in lexicographic order.
def good (colors : Array Nat) := Id.run do
  let mut first := Array.replicate 15 21
  let mut doubles := #[]
  for i in [:colors.size] do
    let c := colors[i]!
    let a := first[c]!
    if a == 22 then return false
    if a < 21 then
      doubles := doubles.push (21*a+i)
      first := first.set! c 22
    else first := first.set! c i
  return wins doubles

def starGet (x i : Nat) := (x >>> (4*i)) % 16
def colorId (i j : Nat) := pp.toList.idxOf (min i j,max i j)
def baseColors := (pairs 8).map fun (i,j) => colorId i j
-- Precompute which 8-vertex edges appear in each of the eight deletions.
def decks := (ran 8).map fun d => ((pairs 8).zipIdx.filter fun ((i,j),_) => i != d && j != d).map Prod.snd
def draw (a b c : Nat) := ((pairs 8).zipIdx).map fun ((i,j),k) =>
  if j < 6 then baseColors[k]! else if i == 6 then c else if j == 6 then starGet a i else starGet b i
def firstBase := edges.map fun (i,j) => colorId i j
def firstFrame (a : Nat) := edges.zipIdx.map fun ((i,j),k) => if j == 6 then starGet a i else firstBase[k]!
def allow (i : Nat) := ((pp.zipIdx).filter fun ((a,b),_) => a != i && b != i).map Prod.snd
def generateWith (test : Nat → Bool) (i x used : Nat) : Nat → Array Nat
  | 0 => if test x then #[] else #[x]
  | k+1 => (allow i).flatMap fun c =>
    if used &&& bit c != 0 then #[] else generateWith test (i+1) (x ||| (c <<< (4*i))) (used ||| bit c) k
def generate := generateWith (fun x => good (firstFrame x))
def stars := generate 0 0 0 6
def outsideWith (test : Nat → Array Nat → Bool) (a b : Nat) := Id.run do
  let mut used := 0
  for i in [:6] do
    let p := starGet a i
    let q := starGet b i
    if p == q then return false
    used := used ||| bit p ||| bit q
  for c in [:15] do
    if bit c &&& used == 0 then
      let F := draw a b c
      if !(ran 6).any (fun d => test d (decks[d]!.map (F[·]!))) then return true
  return false

def outside := outsideWith (fun _ => good)

end RainbowSix
namespace RainbowSix
def perms : Nat → Array Nat
  | 0 => #[0]
  | k+1 => (perms k).flatMap fun p => ((ran 6).filter fun v =>
      (ran k).all (fun i => starGet p i != v)).map (fun v => p ||| (v <<< (4*k)))
def transforms := (perms 6).map fun p =>
  (p, pp.map fun (i,j) => colorId (starGet p i) (starGet p j))
def permute (x : Nat) (t : Nat × Array Nat) := Id.run do
  let mut y := 0
  for i in [:6] do
    y := y ||| (t.2[starGet x i]! <<< (4*starGet t.1 i))
  return y
abbrev Transform := Nat × Array Nat
def orbitsWith (maps : Array Transform) (ss : Array Nat) := Id.run do
  let mut covered : Std.HashSet Nat := {}
  let mut reps := #[]
  for x in ss do
    if !covered.contains x then
      reps := reps.push x
      for t in maps do covered := covered.insert (permute x t)
  return reps

def orbits := orbitsWith transforms
def graphWith (compatible : Nat → Nat → Bool) (maps : Array Transform) (ss : Array Nat) (reps : Array Nat) : Option (Array Nat) := Id.run do
  let mut index : Std.HashMap Nat Nat := {}
  for i in [:ss.size] do index := index.insert ss[i]! i
  let mut result := Array.replicate ss.size 0
  let mut seen := Array.replicate ss.size false
  for a in reps do
    let ns := ss.filter (compatible a)
    for t in maps do
      let some i := index.get? (permute a t) | return none
      if !seen[i]! then
        seen := seen.set! i true
        let mut row := 0
        for b in ns do
          let some j := index.get? (permute b t) | return none
          row := row ||| bit j
        result := result.set! i row
  if seen.all id then return some result else return none

def graph := graphWith outside transforms

-- Enumerate candidates through any required cell. The first usable color of a
-- vertex already named in the partial selection is skipped by clearing its bit.
def cells (ss : Array Nat) := Id.run do
  let mut cover := Array.replicate 90 0
  for k in [:ss.size] do
    for i in [:6] do
      let cell := 15*i+starGet ss[k]! i
      cover := cover.set! cell (cover[cell]! ||| bit k)
  return cover
def duties (x : Nat) := (ran 6).foldl (fun u i => u ||| bit (15*i+starGet x i)) 0
-- Counts need only run to the current best bound.
def below (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if s == 0 then 0 else 1 + below (s &&& (s-1)) k

def everyBit (s : Nat) (f : Nat → Bool) : Nat → Bool
  | 0 => s == 0
  | fuel+1 => if s == 0 then true else
    let rest := s &&& (s-1)
    f ((s-rest).log2) && everyBit rest f fuel

def exclude (g cover use : Array Nat) (needed pool : Nat) : Nat → Bool
  | 0 => false
  | fuel+1 => Id.run do
    if needed == 0 then return false
    let mut m := g.size+1
    let mut best := 0
    for i in [:90] do
      if needed.testBit i then
        let q := pool &&& cover[i]!
        if q == 0 then return true
        let k := below q m
        if k < m then m := k; best := q
    return everyBit best (fun v =>
      exclude g cover use (needed ^^^ (needed &&& use[v]!)) (pool &&& g[v]!) fuel) m

def check := Id.run do
  let ss := stars
  let reps := orbits ss
  if ss.size != 4140 || reps.size != 10 then return false
  let some g := graph ss reps | return false
  let cv := cells ss
  let need := (ran 90).foldl (fun z k => if cv[k]! == 0 then z else z ||| bit k) 0
  -- There are ten missing colors at each of the six base vertices.
  if (ran 6).any (fun i => ((ran 15).filter (fun c => need.testBit (15*i+c))).size != 10) then return false
  let use := ss.map duties
  for a in reps do
    let i := ss.toList.idxOf a
    if !exclude g cv use (need ^^^ use[i]!) g[i]! 10 then return false
  return true

theorem rainbow_six_exclusion : check = true := by native_decide
#print axioms rainbow_six_exclusion
end RainbowSix
