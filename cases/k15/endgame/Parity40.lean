import Score40

/- Rows of a necessary exact cover for a failed score-40 split with w=4.
   Outside vertices 0..4 belong to the parity set. -/
namespace Parity40
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def singles := (Array.range 9).map (fun i => 1 <<< i)
def edges := singles.flatMap (fun a => (singles.filter (· > a)).map (a + ·))
def oddTriples := (Array.range 512).filter fun t =>
  (singles.filter (fun i => t &&& i != 0)).size == 3 &&
  (singles.filter (fun i => t &&& i &&& 31 != 0)).size % 2 == 1

/-- Convert the fourteen frame types to the six row types.
    Entry 6 marks a type absent in the profiles under consideration. -/
def family : Array Nat := #[3,1,2,0,6,1,6,0,5,4,6,5,6,4]
def quotas (r : Array Nat) := Id.run do
  let mut counts := Array.replicate 7 0
  for i in [:14] do
    let j := family[i]!
    counts := counts.set! j (counts[j]! + r[i]!)
  return counts

def remaining := Score40.rows40.filter (fun r =>
    Score40.unresolved.contains (Score40.signature r) && Score40.cross r != 4)

theorem profile_check : remaining.size = 7 ∧
    remaining.all (fun r => r[0]! == 0 && Score40.cross r ≤ 1) = true ∧
    Score40.rows40.all (fun r => Score40.cross r != 4 ||
      !Score40.unresolved.contains (Score40.signature r) ||
      (r[0]! ≤ 1 && quotas r == #[2+r[0]!,4-r[0]!,3-r[0]!,r[0]!,4,2,0])) = true :=
  by native_decide

def meet (t s : Nat) := (singles.filter (fun v => v &&& t &&& s != 0)).size
def fives := (Array.range 512).filter (fun t => meet t 511 == 5)

/-- Check the mixed-edge bound and the two counts that force symmetry
    normalization, using the original graph cut test on each representative. -/
def balanceRule (i : Nat) : Bool := Id.run do
  let k := family[i]!
  if k == 6 then return true
  let pairs := Endgame.edgeSet Score39.examples[i]!
  let r := (pairs.find? (fun p => p &&& 1 != 0)).get! >>> 7
  let outside := (pairs.filter (fun p => p &&& 127 == 0)).map (· >>> 7)
  let marks := (Endgame.blocked pairs 14 112).map (· >>> 7)
  for s in fives do
    if !marks.all (fun t => meet t s % 2 == 1) then continue
    let m := (outside.filter (fun e => meet e s == 1)).length
    let cap := if r &&& s == 0 then 2 else 0
    if m > cap then return false
    if m < cap then continue
    let e := (outside.filter (fun t => meet t s == 2)).length
    let b := (marks.filter (fun t => meet t s == 3)).length
    let ok := match k with
      | 0 => r &&& s != 0 && (e == 1 || e == 2) && b == 2
      | 1 => b == e+1
      | 2 => b == e
      | 3 => r &&& s != 0 && b == 1 && e ≤ 1
      | 4 => e+b == 1
      | _ => e == 0 && b ≤ 1
    if !ok then return false
  return true

theorem balance_rules : (Array.range 14).all balanceRule = true := by native_decide

theorem anchors (x d e t u : Nat) (he : e ≤ x)
    (balance : d+2*t+u = e) (capacity : 2*(2+x)+4+e ≤ 10+d+t) :
    t = 0 ∧ u = 0 ∧ d ≤ x := by omega

def edgeBits (ps : Array Nat) : UInt64 :=
  ps.foldl (fun t p => t ||| (1 <<< (9 + edges.idxOf p).toUInt64)) 0

structure Row where
  resources : UInt64  -- Nine root partners and 36 exterior edges
  marks : UInt64      -- Forty distinct triples
  unit : UInt64       -- One unit of the corresponding color quota
deriving Inhabited

def add (out : Array Row) (k r : Nat) (ps ts : Array Nat) : Array Row := Id.run do
  if !ts.all oddTriples.contains then return out
  let marks := ts.foldl (fun (m : UInt64) t =>
    m ||| (1 <<< (oddTriples.idxOf t).toUInt64)) 0
  return out.push ⟨r.toUInt64 ||| edgeBits ps, marks, 1 <<< (4*k).toUInt64⟩

/-- Root partner outside. Consecutively add absent, single crossing,
    single internal and double rows. -/
def outerRows : Array Row := Id.run do
  let mut out := #[]
  for r in singles do
    let pairs := edges.filter (fun e => e &&& r == 0 && oddTriples.contains (e+r))
    for a in pairs do
      if r < 32 then
        let left := 511-r-a
        for t in oddTriples do
          if left &&& t == t && t < left-t then
            out := add out 3 r #[a] #[r+a,t,left-t]
      for b in pairs do
        if b ≤ a || b &&& a != 0 then continue
        let free := 511-r-a-b
        out := add out 2 r #[a,b] #[r+a,r+b]
        for v in singles do
          if v &&& free != 0 then
            out := add out 1 r #[a,b] #[r+a,r+b,a+v,b+v,free-v]
        if r < 32 then
          for c in pairs do
            if c > b && c &&& free == c then
              out := add out 0 r #[a,b,c] #[r+a,r+b,r+c,r+(free-c)]
  return out

/-- Root partner inside. Two mixed edges and a marked triple of type SZZ. -/
def innerRows : Array Row := Id.run do
  let mut out := #[]
  let mixed := edges.filter (fun e => e ≥ 32 && e &&& 31 != 0)
  for a in mixed do
    for b in mixed do
      if b ≤ a || b &&& a != 0 then continue
      let left := 511-a-b
      for t in oddTriples do
        if t ≥ 32 && t &&& left == t then
          out := add out 4 0 #[a,b,left-t] #[t]
          out := add out 5 0 #[a,b] #[t]
  return out

/-- Representatives after renaming the five S and four Z vertices. -/
def normalized (r : Row) : Bool :=
  if r.resources &&& 1 != 0 then
    r.unit == 1 && r.resources == 1 + edgeBits #[18,12,96]
  else if r.resources &&& 2 != 0 then
    r.unit == 1 && (r.resources == 2 + edgeBits #[9,20,160] ||
                    r.resources == 2 + edgeBits #[9,20,384])
  else true

def rows := (outerRows.filter normalized) ++ innerRows

def has (a b : UInt64) (j : Nat) :=
  if j < 45 then a &&& (1 <<< j.toUInt64) != 0
  else b &&& (1 <<< (j-45).toUInt64) != 0

def rowIndex (rows : Array Row) := (Array.range 85).map fun j =>
  rows.filter fun r => has r.resources r.marks j

@[inline] def fits (a b quota : UInt64) (r : Row) :=
  a &&& r.resources == r.resources && b &&& r.marks == r.marks &&
    quota &&& (15*r.unit) != 0

def choose (incident : Array (Array Row)) (a b quota : UInt64) : Nat := Id.run do
  let early := a &&& 511 != 0 || b &&& 1023 != 0
  let mut best := 85
  let mut count := 0
  for j in [:85] do
    if early && !(j < 9 || (39 ≤ j && j < 55)) then continue
    if !has a b j then continue
    let mut n := 0
    for r in incident[j]! do
      if fits a b quota r then
        n := n+1
        if best != 85 && n ≥ count then break
    if best == 85 || n < count then
      count := n
      best := j
      if n == 0 then break
  return best

/-- Return true only when every possibility is refuted. A missing pivot
    or insufficient fuel is inconclusive. -/
def refute (incident : Array (Array Row)) : Nat → UInt64 → UInt64 → UInt64 → Bool
  | 0, _, _, _ => false
  | k+1, a, b, q =>
    let j := choose incident a b q
    j < 85 && has a b j && (incident[j]!.all fun r =>
      !fits a b q r || refute incident k (a ^^^ r.resources) (b ^^^ r.marks) (q-r.unit))

def incident := rowIndex rows

def test (x : Nat) :=
  let q := (2+x)+16*(4-x)+256*(3-x)+4096*x+65536*4+1048576*2
  refute incident 15 (((1:UInt64) <<< 45)-1) (((1:UInt64) <<< 40)-1) q.toUInt64

theorem size_check : edges.size = 36 ∧ oddTriples.size = 40 ∧
    outerRows.size = 1590 ∧ innerRows.size = 720 := by native_decide

theorem no_cover : test 0 = true ∧ test 1 = true := by native_decide
#print axioms no_cover
end Parity40
