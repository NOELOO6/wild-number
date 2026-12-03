import SeriesRepairs
import Mathlib.Tactic.Linarith

namespace WildSieve.SeriesGeometry

/-- Distinct cuts from each class and bridge need enough quotient vertices.
Odd quotient degrees need a bridge incidence, while each all-bridge triple
uses three such incidences. -/
theorem rank_bound (vertices parts bridges series allBridge oddParts : ℕ)
    (rank : 1 + bridges + series ≤ parts)
    (parity : 2*parts ≤ vertices + oddParts)
    (ends : oddParts + 2*allBridge ≤ 2*bridges) :
    2*(1+series+allBridge) ≤ vertices := by omega

/-- Two oriented cliques on q endpoints each have at most twice the usual
clique cut capacity. -/
theorem clique_cut (a b q : ℕ) (ha : a ≤ q) (hb : b ≤ q) :
    a*(q-a)+b*(q-b) ≤ 2*(q*q/4) := by
  have aux (x : ℕ) (hx : x ≤ q) : x*(q-x) ≤ q*q/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
    have decomp := Nat.sub_add_cancel hx
    nlinarith [sq_nonneg ((x : ℤ) - ((q-x : ℕ) : ℤ)),
               Nat.sub_add_cancel hx]
  exact (Nat.add_le_add (aux a ha) (aux b hb)).trans (by omega)

open WildSieve.RepairDistribution

/-- Knapsack for the two clique cuts, charged q-1 units per class. -/
def cycleCap (h : Nat) : Nat := Id.run do
  let mut a : Array Nat := #[0]
  for i in [1:h+1] do
    let mut best := 0
    for q in [2:min 6 (i+1)+1] do
      best := max best (2*(q*q/4) + a[i+1-q]!)
    a := a.push best
  return a[h]!

def splitDamage (s b : Nat) : Nat := Id.run do
  let mut best := 0
  for u in [:min s 8 + 1] do
    for e in [3*u:min (s+2*u) (2*b-1) + 1] do
      let f := 2*b-1-e
      let v := (f+1-(17-s))/2
      if u+v > 8 then continue
      let br := min ((b-1)^2-4*(u.choose 2+v.choose 2))
        (min (e*(b-1)-8*u.choose 2-max (2*u) (e-b))
             (f*(b-1)-8*v.choose 2-max (2*v) (f-b)))
      let sr := min (cycleCap (min (17-b) (8-u-v))) (min (5*(3*s-e)) (5*(3*(17-s)-f)))
      best := max best (br+sr)
  return best

def shoreCaps : Array Nat := Id.run do
  let mut ds := #[]
  for s in [3:9] do
    let mut best := 0
    for b in [1:10] do best := max best (splitDamage s b)
    ds := ds.push best
  return ds

theorem damages : shoreCaps = #[58,72,80,84,86,90] := by native_decide

def thresholdCount : Nat := Id.run do
  let tab := table 18
  let ds := shoreCaps
  let mut total := 0
  for a in [3:15] do
    let b := 17-a
    let d := ds[min a b - 3]!
    let p := tab[(Shape.mk 1 0 a 0).key]!.coeff
    let q := tab[(Shape.mk 0 0 b 0).key]!.coeff
    for i in [:p.size] do
      for j in [:q.size] do
        let r := 9*a*b-(2*i-1)*(2*j)
        if r < max 366 (max (4*d+134) (max (5*d+76) (6*d+18))) || r+3*b-2*j < 404 then
          total := total + (17:Nat).choose a * p[i]! * q[j]!
  return total

theorem threshold : thresholdCount = 1633997234062286795860494336000 := by native_decide
theorem six_budget : 51000000*(1633997234062286795860494336000 + 1423448568087681465556402176000 +
    542559535832250791567032320000) < 2*32400*pairings 52 := by decide

def preselect : Bool := Id.run do
  let tab := table 17
  let all := weakCount tab 51 3 (51*51+1) 0
  let weakNine := weakCount tab 51 3 318 348
  let weakZero := weakCount tab 51 3 376 416
  return 1000000*(9*all + 42*weakNine) < 64800*pairings 52 &&
         51000000*weakZero < 64800*pairings 52

theorem preselected_budgets : preselect = true := by native_decide
#print axioms preselected_budgets
#print axioms damages
#print axioms threshold
#print axioms six_budget
#print axioms rank_bound
#print axioms clique_cut
end WildSieve.SeriesGeometry
