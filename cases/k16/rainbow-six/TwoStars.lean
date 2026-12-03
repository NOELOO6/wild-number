import RainbowSix
namespace TwoStars
open RainbowSix

-- The two pairs of the second repeated color, in order of the four six-set shapes.
def blue := #[(0,2,1,3),(0,2,1,4),(0,2,4,5),(0,4,2,5)]
def base (k : Nat) := pp.zipIdx.map fun ((a,b),i) =>
  let (s,t,u,v) := blue[k]!
  if a == 2 && b == 3 then 0 else if a == u && b == v then colorId s t else i

def cuts := (ran 6).map fun d => (edges.zipIdx.filter fun ((i,j),_) => i != d && j != d).map Prod.snd
def atLeastFourteen (F : Array Nat) (is : Array Nat) := Id.run do
  let mut seen := 0
  let mut dup := false
  for i in is do
    let x := bit F[i]!
    if seen &&& x != 0 then
      if dup then return false
      dup := true
    seen := seen ||| x
  return true

def info (k : Nat) := Id.run do
  let B := base k
  let absent := ((ran 15).filter fun c => !B.contains c).foldl (fun s c => s ||| bit c) 0
  let repeated := ((ran 15).filter fun c => (B.filter (· == c)).size == 2).foldl (fun s c => s ||| bit c) 0
  let opts := (ran 6).map fun i => (ran 15).filter fun c =>
    !repeated.testBit c && (pp.zipIdx.all fun ((u,v),j) => (u != i && v != i) || B[j]! != c)
  let fixed := edges.map fun (i,j) => if j == 6 then 15+i else B[colorId i j]!
  return (absent,opts,fixed)

def enumerate (opts : Array (Array Nat)) (fixed : Array Nat) (i x used need : Nat) : Nat → Array Nat
  | 0 => Id.run do
    if need != 0 then return #[]
    let F := fixed.map fun v => if v < 15 then v else starGet x (v-15)
    return if cuts.any (atLeastFourteen F) || good F then #[] else #[x]
  | left+1 => Id.run do
    if left == 0 && need &&& (need-1) != 0 then return #[]
    return (opts[i]!).flatMap fun c =>
      if used.testBit c then #[] else enumerate opts fixed (i+1) (x ||| (c <<< (4*i)))
        (used ||| bit c) (need ^^^ (need &&& bit c)) left

def dual (k : Nat) := let (missing,opts,F) := info k
  enumerate opts F 0 0 0 missing 6
theorem double_missing_star_counts : ((ran 4).map (fun k => (dual k).size)) = #[0,440,52,86] := by
  native_decide
#print axioms double_missing_star_counts

-- All six-sets using both new vertices, obtained by deleting two base vertices.
def octEdges := pairs 8
def pairCuts : Array (Array Nat) := pp.map fun ab =>
  (ran 28).filter fun z =>
    let ij := octEdges[z]!
    ij.1 != ab.1 && ij.1 != ab.2 && ij.2 != ab.1 && ij.2 != ab.2
def pairBase (k : Nat) := (pairs 8).map fun (i,j) =>
  if j < 6 then (base k)[colorId i j]! else 15
def allowedCountWith (test : Array Nat → Bool) (B : Array Nat) (a b : Nat) := Id.run do
  let mut used := 0
  for i in [:6] do
    let x := starGet a i
    let y := starGet b i
    if x == y then return 0
    used := used ||| bit x ||| bit y
  let mut count := 0
  for c in [:15] do
    if !used.testBit c then
      let F := (pairs 8).zipIdx.map fun ((i,j),l) => if j < 6 then B[l]!
        else if i == 6 then c else if j == 6 then starGet a i else starGet b i
      if !pairCuts.any (atLeastFourteen F) && !(ran 6).any (fun d => test (decks[d]!.map (F[·]!))) then
        count := count+1
  return count

def allowedCount := allowedCountWith good

def dualPairsWith (test : Array Nat → Bool) (k : Nat) := Id.run do
  let B := pairBase k
  let ss := dual k
  let mut g := Array.replicate ss.size 0
  let mut n := 0
  let mut edgeChoices := 0
  let mut triangles := 0
  for i in [:ss.size] do
    for j in [:i] do
      let options := allowedCountWith test B ss[i]! ss[j]!
      if options > 0 then
        -- Indices of previously discovered common neighbors are below j.
        if g[i]! &&& g[j]! != 0 then triangles := triangles+1
        g := g.set! i (g[i]! ||| bit j)
        n := n+1
        edgeChoices := edgeChoices+options
  return (n,edgeChoices,triangles == 0)
def dualPairs := dualPairsWith good

theorem two_dual_stars : dualPairs 2 = (4,4,true) ∧ dualPairs 3 = (198,534,true) := by
  native_decide
end TwoStars
