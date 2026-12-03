import ChooseFailure

namespace WildSieve.SeriesRepairs
open WildSieve.RepairDistribution

/-- The outgoing ends are distinguished by walking along the ordered cycle.
The singleton cannot supply either end of an internally connected piece. -/
def piece (tab : Array Row) (root triples : Nat) : Nat :=
  (if triples > 0 then 6*triples*tab[(Shape.mk (root+1) 0 (triples-1) 0).key]!.total else 0) +
  (if triples ≥ 2 then 9*triples*(triples-1)*tab[(Shape.mk root 2 (triples-2) 0).key]!.total else 0)

def marked (tab : Array Row) (length : Nat) : Nat := Id.run do
  let mut tail := (Array.replicate 18 0).set! 0 1
  for _ in [:length-1] do
    let mut next := Array.replicate 18 0
    for k in [:18] do
      for j in [1:k+1] do
        next := next.modify k (· + k.choose j * piece tab 0 j * tail[k-j]!)
    tail := next
  let mut ways := 0
  for j in [1:18] do
    ways := ways + (17:Nat).choose j * piece tab 1 j * tail[17-j]!
  return ways/2

/-- Recover the totals of maximal classes of lengths seven, eight and nine. -/
def largeClasses (tab : Array Row) : Nat :=
  let c9 := marked tab 9
  let c8 := marked tab 8 - (9:Nat).choose 8*c9
  let c7 := marked tab 7 - (9:Nat).choose 7*c9 - (8:Nat).choose 7*c8
  c7+c8+c9

def damage (s b q : Nat) : Nat := Id.run do
  let k := max (q-1) (b-1)
  let mut loss := 3*k*s
  for u in [:s+1] do
    loss := min loss (2*(s-u)*(k-(q-1))+8*u.choose 2)
  let h := 17-b
  return min ((b-1)^2+min (q*h) (h*(h+1))) (3*k*s-loss)

def weak (tab : Array Row) (four five ordinary total : Nat) : Nat := Id.run do
  let mut result := 0
  for a in [3:15] do
    let b := 17-a
    let mut cap := 0
    for br in [1:10] do cap := max cap (damage (min a b) br 6)
    let left := tab[(Shape.mk 1 0 a 0).key]!.coeff
    let right := tab[(Shape.mk 0 0 b 0).key]!.coeff
    for i in [:left.size] do
      for j in [:right.size] do
        let r := 9*a*b - (2*i-1)*(2*j)
        if r < max ordinary (max (4*cap+four) (5*cap+five)) || r+3*b-2*j < total then
          result := result + (17:Nat).choose a * left[i]! * right[j]!
  return result

def counts : Nat × Nat × Nat := Id.run do
  let tab := table 18
  let coeff := tab[(Shape.mk 1 0 17 0).key]!.coeff
  let mut high := 0
  for b in [10:coeff.size] do high := high + coeff[b]!
  return (high, largeClasses tab, weak tab 108 24 348 384)

theorem census : counts = (1423448568087681465556402176000, 542559535832250791567032320000,
    944491347880257997869867417600) := by native_decide

theorem joint_budget : 51000000*(1423448568087681465556402176000 + 542559535832250791567032320000 +
    944491347880257997869867417600) < 2*25200*pairings 52 := by decide

#print axioms census
#print axioms joint_budget
end WildSieve.SeriesRepairs
