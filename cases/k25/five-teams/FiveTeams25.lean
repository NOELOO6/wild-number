import Std

namespace WildTeams.FiveByFive
set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev Edge := Nat × Nat
abbrev Shape := Nat × Edge × Edge
def labels := List.range 5
def bit (x : Nat) := 1 <<< x
def edge (a b : Nat) := (min a b,max a b)
def shape (h : Nat) (e f : Edge) : Shape := if e.1 < f.1 then (h,e,f) else (h,f,e)
def shapes := labels.flatMap fun h =>
  let rest := labels.erase h
  rest.tail.map fun y =>
    let last := rest.tail.erase y
    shape h (rest[0]!,y) (last[0]!,last[1]!)

def perms : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun x => (perms n (xs.erase x)).map (x :: ·)
def relabel (s : List Nat) (p : Shape) :=
  let move := fun (e : Edge) => edge s[e.1]! s[e.2]!
  shape s[p.1]! (move p.2.1) (move p.2.2)
def actions := (perms 5 labels).map fun s => shapes.map fun p => shapes.idxOf (relabel s p)

def digits (s : String) := s.toList.map (fun c => c.toNat-48)
def grouping := digits "2000442111210133224043433"

/-- The seven triples and final four-set, intersected with each labeled team. -/
def slots : Array (Array Nat) := Id.run do
  let mut count := Array.replicate 5 0
  let mut rows := Array.replicate 8 (Array.replicate 5 0)
  for (t,i) in grouping.zipIdx do
    let b := min (i/3) 7
    rows := rows.modify b (fun r => r.modify t (· ||| bit count[t]!))
    count := count.modify t (·+1)
  return rows

/-- Every nontrivial cut has a unique side omitting the four-set. -/
def sides := (List.range' 1 127).map fun v => labels.map fun t =>
  (List.range 7).foldl (fun a i => if v &&& bit i != 0 then a ||| slots[i]![t]! else a) 0
def support (test : List Nat → Bool) := sides.zipIdx.foldl (fun a (s,i) =>
  if test s then a ||| bit i else a) 0

def permutes (s : List Nat) (v : Nat) := labels.foldl (fun b i =>
  if v &&& bit i != 0 then b ||| bit s[i]! else b) 0
def crosses (e : Edge) := (perms 5 labels).map fun s =>
  support (fun cut => permutes s cut[e.1]! == cut[e.2]!)

def respects (v : Nat) (e : Edge) := (v &&& bit e.1 != 0) == (v &&& bit e.2 != 0)
def homeSides (h : Nat) (p : Shape) :=
  support (fun cut => respects cut[h]! p.2.1 && respects cut[h]! p.2.2)

/-- Number of failing pairs of cross-team bijections out of 120², with the
home matching specified. Calculate all three cut supports independently. -/
def priceRow (p : Shape) : List Nat :=
  let left := crosses p.2.1
  let right := crosses p.2.2
  shapes.map fun q =>
    let internal := homeSides p.1 q
    left.foldl (fun n a =>
      let v := a &&& internal
      if v == 0 then n else n+right.countP (fun b => v &&& b != 0)) 0
def prices := shapes.map priceRow

/-- All five near-matchings on one team use different byes and disjoint edges.
Compare their full range with the relabelings of the cyclic factorization. -/
def localFamilies : List (List Nat) := Id.run do
  let mut families := [[]]
  for h in labels do
    families := families.flatMap fun old => (List.range' (3*h) 3).filterMap fun j =>
      let e := shapes[j]!.2
      if old.all (fun i => let f := shapes[i]!.2
          e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2)
        then some (old ++ [j]) else none
  return families

def base := shapes.zipIdx.filterMap fun (p,i) =>
  if (p.2.1.1+p.2.1.2)%5 == (2*p.1)%5 then some i else none
def familyMoves := actions.map fun perm => base.map fun i => perm[i]!
theorem local_complete : localFamilies.length=6 ∧
    localFamilies.all (fun f => familyMoves.any (fun g => g.all (fun v => f.contains v))) = true := by
  native_decide

def assignments : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (assignments k).flatMap fun a => (List.range 3).map (· :: a)

def profiles := ((include_str "profiles.txt").splitOn "\n").filterMap fun s =>
  match s.splitOn " " with
  | [w,h,b] => some (digits w,h.toNat!,b.toNat!)
  | _ => none

def bounded (entry : List Nat × Nat × Nat) : Bool := Id.run do
  let (weights,h,bnd) := entry
  let matrix := prices
  let baseline := (List.range 15).foldl (fun v i =>
    if i/3==h then v else v + weights[i]! * matrix[i]!.sum) 0
  let moves := familyMoves
  for a in assignments 5 do
    if (List.range 3).all (fun i => a.count i == weights[3*h+i]!) then
      if !(moves.any (fun f =>
          let fixed := labels.foldl (fun v j => v + matrix[3*h+a[j]!]![f[j]!]!) 0
          baseline+15*fixed ≤ bnd)) then return false
  return bnd ≤ 181536

def counts := (List.range 6).flatMap fun a => (List.range (6-a)).map (fun b => [a,b,5-a-b])
def edges := labels.flatMap fun a => (labels.drop (a+1)).map (fun b => (a,b))
def affected := shapes.map fun p => (edges.idxOf p.2.1, edges.idxOf p.2.2)

def possible : List (List Nat) := Id.run do
  let mut hist : List (List Nat × Array Nat) := [([],Array.replicate 10 0)]
  for h in labels do
    hist := hist.flatMap fun (old,freq) => counts.filterMap fun cs => Id.run do
      let mut use := freq
      for j in [:3] do
        let (e,f) := affected[3*h+j]!
        use := (use.modify e (·+cs[j]!)).modify f (·+cs[j]!)
      return if use.all (·≤5) then some (old++cs,use) else none
  return hist.map Prod.fst

def represented :=
  let moves := actions
  profiles.flatMap fun entry => moves.map fun p => p.map (fun i => entry.1[i]!)
theorem quotient_complete : possible.length=513 ∧
    possible.all (fun x => represented.contains x) = true := by native_decide
theorem all_prices : profiles.length=13 ∧ profiles.all bounded = true := by native_decide

#print axioms local_complete
#print axioms quotient_complete
#print axioms all_prices
end WildTeams.FiveByFive
