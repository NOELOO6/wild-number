import TwoColors15

namespace SixColors15
open Teams
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- All k-subsets of the supplied point labels, as bit masks. -/
def chooseMasks : Nat → List Nat → List Nat
  | 0, _ => [0]
  | _+1, [] => []
  | k+1, x::xs => (chooseMasks k xs).map (· ||| bit x) ++ chooseMasks (k+1) xs

def ordinary := List.range' 1 15
def inside (m : Matching) (s : Nat) := (m.filter (fun e => e &&& s == e)).length

def consecutive : List Nat → Matching
  | x::y::zs => pair x y :: consecutive zs
  | _ => []

/-- A single matching is determined up to permutations of the six mates
    and their complement by the location of its root mate and its edge count. -/
def oneMatching (named : Bool) (d : Nat) : Matching :=
  let rt := if named then 1 else 7
  let m := (List.range' 1 6).erase rt
  let y := (List.range' 7 9).erase rt
  let free := m.drop (2*d)
  pair 0 rt :: consecutive (m.take (2*d)) ++
    (free.zip y).map (fun (a,b) => pair a b) ++ consecutive (y.drop free.length)

def badCounts (named : Bool) (d : Nat) : List Nat :=
  let p := oneMatching named d
  [4,5,6].map (fun l => ((chooseMasks l (List.range' 1 6)).flatMap (fun a =>
    (chooseMasks (6-l) (List.range' 7 9)).map (fun b => a ||| b ||| 1))).countP
      (fun s => inside p s ≥ 3))

def badRows : List (List Nat) := [[0,0,0],[18,0,0],[25,4,0],[36,6,1],
    [30,0,0],[45,6,0],[44,14,1]]

theorem single_matching_census :
    (List.range 7).all (fun i => badCounts (i≥4) (i%4) == badRows[i]!) = true := by native_decide

/-- Half-lengths of the alternating cycles, with the root cycle first. -/
def parts : Nat → Nat → Nat → List (List Nat)
  | 0, total, _ => if total == 0 then [[]] else []
  | fuel+1, total, least =>
      if total == 0 then [[]]
      else ((List.range (total+1)).filter (· ≥ least)).flatMap (fun j =>
        (parts fuel (total-j) j).map (j :: ·))

def rootedTypes := (List.range' 2 7).flatMap (fun j => (parts 3 (8-j) 2).map (j :: ·))

def pairOfType (ls : List Nat) : Matching × Matching := Id.run do
  let mut start := 0
  let mut p := []
  let mut q := []
  for k in ls do
    for i in [:k] do
      p := pair (start+2*i) (start+2*i+1) :: p
      q := pair (start+2*i+1) (start+(2*i+2)%(2*k)) :: q
    start := start+2*k
  return (p,q)

def reward : Array Nat := #[0,11,24]
def pairBound : Array (Array Nat) := #[#[12,17,32],#[17,28,41],#[32,41,64]]

def checkPair (ls : List Nat) : Bool := Id.run do
  let (p,q) := pairOfType ls
  let u := 1
  let v := 2*ls.head!-1
  let rest := (ordinary.erase u).erase v
  for common in chooseMasks 4 rest do
    let m := common ||| pair u v
    let a := inside p m
    let b := inside q m
    let yy := rest.filter (fun j => !common.testBit j)
    let repeated := (chooseMasks 2 yy).countP (fun y =>
      inside p (common ||| y) == 2 && inside q (common ||| y) == 2)
    if 2*repeated + reward[a]!*(a-inside p common) + reward[b]!*(b-inside q common) >
        pairBound[a]![b]! then return false
  return true

theorem pair_census : rootedTypes.length = 11 ∧ rootedTypes.all checkPair = true := by native_decide

/-- Degree histograms for colors with and without their mate in the prescribed six. -/
def compositions : Nat → Nat → List (List Nat)
  | 0, total => if total == 0 then [[]] else []
  | k+1, total => (List.range (total+1)).flatMap (fun d =>
    (compositions k (total-d)).map (d :: ·))

def copies (counts : List Nat) := counts.zipIdx.flatMap (fun (n,d) => List.replicate n d)

def histograms := (compositions 3 6).flatMap (fun u =>
  ((compositions 4 9).filter (fun v => (copies u).sum+(copies v).sum == 15)).map (fun v => (u,v)))

def checkHistogram (u v : List Nat) : Bool := Id.run do
  let a := copies u
  let b := copies v
  let bill := (unorderedPairs a (fun r s => pairBound[r]![s]!)).sum
  let paid := (a.map (fun d => 2*d*reward[d]!)).sum
  let pairCost := (bill-paid)/2
  let bad := fun j => ((a.map (fun d => badRows[4+d]![j]!)).sum +
    (b.map (fun d => badRows[d]![j]!)).sum)
  let four := 540-bad 0-pairCost
  let five := 54-bad 1
  let six := 1-bad 2
  let high := five+4*six
  return decide (6 ≤ four+five+six ∧ (6 ≤ high ∨ 15 < 2*four+2*high))

theorem all_histograms : histograms.length = 304 ∧
    histograms.all (fun (u,v) => checkHistogram u v) = true := by native_decide

theorem six_light_splits : TwoColors15.shortMatchings.all (fun a =>
    TwoColors15.shortMatchings.all (fun b =>
      a.any (fun e => b.contains e) || min a.length b.length > 1 ||
      decide (6 ≤ ((List.range 64).filter (fun s =>
        s.testBit 0 && Endgame.number s == 3 && TwoColors15.works a b s)).length))) = true := by native_decide

/-- A partition with a pair containing five or six mates has at most one other
    pair containing four. Without such a pair there are at most three four-mate pairs. -/
theorem frame_multiplicity : (compositions 5 6).all (fun a =>
    a.any (· > 3) || (let sums := unorderedPairs a (· + ·)
    let q := sums.countP (· ≥ 5)
    decide (q ≤ 1 ∧ sums.count 4 + 2*q ≤ 3))) = true := by native_decide

#print axioms single_matching_census
#print axioms pair_census
#print axioms all_histograms
#print axioms six_light_splits
#print axioms frame_multiplicity
end SixColors15
