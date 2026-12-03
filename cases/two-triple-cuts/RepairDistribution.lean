import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WildSieve.RepairDistribution
open Finset

/-- Removing fewer layouts than the forest sieve supplies leaves a witness. -/
theorem survive {α ι : Type*} [DecidableEq α] (near : Finset α) (colors : Finset ι)
    (weak : ι → Finset α) (h : ∑ c ∈ colors, (weak c).card < near.card) :
    ∃ x ∈ near, ∀ c ∈ colors, x ∉ weak c := by
  classical
  by_contra! fail
  have cover : near ⊆ colors.biUnion weak := by
    intro x hx
    obtain ⟨c, hc, hx'⟩ := fail x hx
    exact mem_biUnion.mpr ⟨c, hc, hx'⟩
  exact (Nat.not_lt_of_ge ((card_le_card cover).trans card_biUnion_le)) h

/-- Transfer a bound on the fraction of weak matchings to a collection of
    colors. The hypotheses allow layouts and matchings to have different
    denominators. The strict integer budget guarantees a surviving layout. -/
theorem density_survive {α ι : Type*} [DecidableEq α] (near : Finset α)
    (colors : Finset ι) (weak : ι → Finset α) (L P W num den : ℕ)
    (hL : 0 < L) (density : num*L ≤ den*near.card)
    (rates : ∀ c ∈ colors, (weak c).card*P ≤ W*L)
    (budget : den*(colors.card*W) < num*P) :
    ∃ x ∈ near, ∀ c ∈ colors, x ∉ weak c := by
  classical
  apply survive near colors weak
  have sum_bound : (∑ c ∈ colors, (weak c).card)*P ≤ colors.card*W*L := calc
    _ = ∑ c ∈ colors, (weak c).card*P := Finset.sum_mul _ _ _
    _ ≤ ∑ _ ∈ colors, W*L := Finset.sum_le_sum rates
    _ = _ := by simp [Nat.mul_assoc]
  apply Nat.lt_of_not_ge
  intro h
  have lower : num*P*L ≤ den*((∑ c ∈ colors, (weak c).card)*P) := calc
    _ = num*L*P := by ac_rfl
    _ ≤ den*near.card*P := Nat.mul_le_mul_right P density
    _ ≤ den*(∑ c ∈ colors, (weak c).card)*P :=
      Nat.mul_le_mul_right P (Nat.mul_le_mul_left den h)
    _ = _ := by ac_rfl
  have upper := Nat.mul_le_mul_left den sum_bound
  have impossible := lower.trans upper
  rw [← Nat.mul_assoc] at impossible
  exact (Nat.not_lt_of_ge impossible) (Nat.mul_lt_mul_of_pos_right budget hL)

/-- The entries count labelled blocks with one, two, and three sockets and at most one larger block. -/
structure Shape where
  one : Nat
  two : Nat
  three : Nat
  extra : Nat := 0
  deriving Inhabited

def Shape.regular (d : Shape) := d.one + d.two + d.three
def Shape.size (d : Shape) := d.regular + (if d.extra == 0 then 0 else 1)
def Shape.sockets (d : Shape) := d.one + 2*d.two + 3*d.three + d.extra

/-- Table order is first by size, then by the first and second entries. -/
def Shape.key (d : Shape) : Nat :=
  let k := d.size
  let before := k*(k+1)*(k+2)/6 + 2*((k-1)*k*(k+1)/6)
  let group := if d.extra == 0 then 0 else
    (k+1)*(k+2)/2 + (if d.extra == 5 then k*(k+1)/2 else 0)
  before + group + d.one*(2*d.regular+3-d.one)/2 + d.two

def pairings : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1)*pairings n

structure Row where
  total : Nat
  coeff : Array Nat
  deriving Inhabited

def addScaled (out : Array Nat) (p : Array Nat) (w : Nat) : Array Nat := Id.run do
  let mut v := out
  for i in [:p.size] do
    v := v.modify i (· + w*p[i]!)
  return v

/-- Connected pairings after opening one socket, summed over the choice of socket. -/
def opened (tab : Array Row) (d : Shape) : Array Nat := Id.run do
  let mut v := Array.replicate d.size 0
  if d.one > 0 && d.size == 1 then
    v := v.set! 0 1
  if d.two > 0 then
    let p := tab[(Shape.mk (d.one+1) (d.two-1) d.three d.extra).key]!
    v := addScaled v p.coeff (2*d.two)
  if d.three > 0 then
    let p := tab[(Shape.mk d.one (d.two+1) (d.three-1) d.extra).key]!
    v := addScaled v p.coeff (3*d.three)
  if d.extra == 4 then
    v := addScaled v tab[(Shape.mk d.one d.two (d.three+1) 0).key]!.coeff 4
  if d.extra == 5 then
    v := addScaled v tab[(Shape.mk d.one d.two d.three 4).key]!.coeff 5
  return v

/-- The shore containing a fixed first block is counted only once. -/
def row (tab : Array Row) (d : Shape) : Row := Id.run do
  if d.size == 0 || d.sockets % 2 == 1 then return ⟨0,#[]⟩
  let r : Shape := if d.one > 0 then ⟨1,0,0,0⟩ else if d.two > 0 then ⟨0,1,0,0⟩
    else if d.three > 0 then ⟨0,0,1,0⟩ else ⟨0,0,0,d.extra⟩
  let x := d.one-r.one
  let y := d.two-r.two
  let z := d.three-r.three
  let mut disconnected := 0
  let mut marked := Array.replicate d.size 0
  for i in [:x+1] do
    for j in [:y+1] do
      for k in [:z+1] do
        let choices := if d.extra > r.extra then [0,d.extra] else [0]
        for large in choices do
          let a : Shape := ⟨i+r.one,j+r.two,k+r.three,r.extra+large⟩
          let b : Shape := ⟨x-i,y-j,z-k,d.extra-r.extra-large⟩
          if b.size == 0 then continue
          let ways := x.choose i * y.choose j * z.choose k
          if a.sockets % 2 == 0 then
            disconnected := disconnected + ways*tab[a.key]!.total*pairings b.sockets
          else
            let p := opened tab a
            let q := opened tab b
            for u in [:p.size] do
              for v in [:q.size] do
                marked := marked.modify (u+v+1) (· + ways*p[u]!*q[v]!)
  let total := pairings d.sockets - disconnected
  let mut coeff := Array.replicate d.size 0
  let mut positive := 0
  for i in [1:d.size] do
    let n := marked[i]! / i
    coeff := coeff.set! i n
    positive := positive + n
  return ⟨total, coeff.set! 0 (total-positive)⟩

def table (maxBlocks : Nat) : Array Row := Id.run do
  let mut tab := #[]
  for k in [:maxBlocks+1] do
    for e in (if k == 0 then [0] else [0,4,5]) do
      let m := if e == 0 then k else k-1
      for i in [:m+1] do
        for j in [:m-i+1] do
          let d : Shape := ⟨i,j,m-i-j,e⟩
          tab := tab.push (row tab d)
  return tab

/-- Count the two-component long failures missing either swap threshold.
    The root belongs to the shore with a triples. -/
def weakCount (tab : Array Row) (n minTriples ordinary allSwaps : Nat) : Nat := Id.run do
  let e := if n%3 == 0 then 0 else 3+n%3
  let t := (n-e)/3
  let mut result := 0
  for a in [:t+1] do
    let b := t-a
    for left in (if e == 0 then [0] else [0,e]) do
      let right := e-left
      if (left == 0 && a < minTriples) || (right == 0 && b < minTriples) then continue
      let p := tab[(Shape.mk 1 0 a left).key]!.coeff
      let q := tab[(Shape.mk 0 0 b right).key]!.coeff
      let va := 3*a+left
      let vb := 3*b+right
      for i in [:p.size] do
        for j in [:q.size] do
          let repair := va*vb - (2*i-1)*(2*j)
          if repair < ordinary || repair + (vb-2*j) < allSwaps then
            result := result + t.choose a * p[i]! * q[j]!
  return result

/-- Order, minimum free triples on a shore without a large block, two
    repair thresholds, and the certified fraction of near-winning layouts. -/
structure Claim where
  n : Nat
  minTriples : Nat
  ordinary : Nat
  allSwaps : Nat
  numerator : Nat
  denominator : Nat

def claims : List Claim := [
    ⟨15,2,44,48,20300,1401400⟩, ⟨19,2,60,64,94762,1000000⟩,
    ⟨21,2,72,76,1673,1000000⟩, ⟨23,2,96,100,160512,1000000⟩,
    ⟨25,2,84,88,80538,1000000⟩, ⟨27,2,104,108,4775,1000000⟩,
    ⟨29,2,132,136,147861,1000000⟩, ⟨31,2,108,112,86982,1000000⟩,
    ⟨33,2,144,148,25898,1000000⟩, ⟨35,2,168,172,149252,1000000⟩,
    ⟨37,2,172,176,102031,1000000⟩, ⟨39,2,184,188,54480,1000000⟩,
    ⟨41,2,204,208,156430,1000000⟩, ⟨43,2,208,212,118344,1000000⟩,
    ⟨45,2,224,228,80259,1000000⟩, ⟨47,2,240,244,164786,1000000⟩,
    ⟨49,2,248,252,133204,1000000⟩, ⟨51,2,260,264,100958,1000000⟩,
    ⟨51,3,338,372,1,1000⟩ ]

def audit : Bool := Id.run do
  let tab := table 17
  for c in claims do
    let weak := weakCount tab c.n c.minTriples c.ordinary c.allSwaps
    if c.n*c.denominator*weak ≥ c.numerator*pairings (c.n+1) then return false
  return weakCount tab 51 3 338 372 == 36124178328707746090125312000

theorem all_budgets : audit = true := by native_decide

theorem budget51 : 1000*51*36124178328707746090125312000 < pairings 52 := by decide

/-- Upper bound for cross-shore spoilers of one connected color at K51.
    b counts its bridges and m counts ordinary vertices on the smaller shore. -/
def crossDamage (b m : Nat) : Nat := Id.run do
  let k := max 8 (b-1)
  let s := m/3
  let mut loss := k*m
  for u in [:s+1] do
    loss := min loss (2*(s-u)*(k-8) + 8*u.choose 2)
  let h := 17-b
  return min (k*m-loss) ((b-1)^2 + min (9*h) (h*(h+1)))

def worstCross (m : Nat) : Nat := Id.run do
  let mut worst := 0
  for b in [1:14] do worst := max worst (crossDamage b m)
  return worst

/-- Per fixed color, the two-component exceptions and the connected
    high-bridge exceptions are disjoint and are counted separately. -/
def protectionCounts : Nat × Nat := Id.run do
  let tab := table 18
  let bridges := tab[(Shape.mk 1 0 17 0).key]!.coeff
  let mut high := 0
  for b in [14:bridges.size] do high := high + bridges[b]!
  let mut weak := 0
  for a in [3:15] do
    let b := 17-a
    let p := tab[(Shape.mk 1 0 a 0).key]!.coeff
    let q := tab[(Shape.mk 0 0 b 0).key]!.coeff
    let damage := worstCross (3*min a b)
    for i in [:p.size] do
      for j in [:q.size] do
        let r := 9*a*b - (2*i-1)*2*j
        if r < 338 || r+3*b-2*j < 372 || r < 3*damage+12 then
          weak := weak + Nat.choose 17 a * p[i]! * q[j]!
  return (weak,high)

theorem protectedCounts : protectionCounts =
    (41661435042159724056545280000,15869484256103423469748224000) := by
  native_decide

theorem protection_budget :
    51000*(41661435042159724056545280000+15869484256103423469748224000) <
      pairings 52 := by decide

/-- If all candidate repairs beyond a charged set remain available, a strict
    total budget gives one eligible layout with more than k surviving repairs. -/
theorem many_clean_repairs {α : Type*} (eligible : Finset α)
    (gain charge stable : α → ℕ) (k : ℕ)
    (covered : ∀ x ∈ eligible, gain x ≤ stable x + charge x)
    (budget : k * eligible.card + ∑ x ∈ eligible, charge x < ∑ x ∈ eligible, gain x) :
    ∃ x ∈ eligible, k < stable x := by
  classical
  by_contra! small
  have bound : ∑ x ∈ eligible, gain x ≤ ∑ x ∈ eligible, (k + charge x) := by
    apply Finset.sum_le_sum
    intro x hx
    exact (covered x hx).trans (Nat.add_le_add_right (small x hx) _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at bound
  rw [Nat.mul_comm k eligible.card] at budget
  exact (Nat.not_lt_of_ge bound) budget

/-- Pairing count and ordinary repair count on the specified rooted shore. -/
def shoreGain (tab : Array Row) (t a : Nat) : Nat × Nat := Id.run do
  let b := t-a
  let p := tab[(Shape.mk 1 0 a 0).key]!.coeff
  let q := tab[(Shape.mk 0 0 b 0).key]!.coeff
  let mut count := 0
  let mut gain := 0
  for i in [:p.size] do
    for j in [:q.size] do
      let weight := Nat.choose t a * p[i]! * q[j]!
      count := count + weight
      gain := gain + weight * (9*a*b - (2*i-1)*(2*j))
  return (count,gain)

/-- The middle entry is the largest obstruction incidence over all 1,575
    rooted cycle types, checked by cut_transfer.py. -/
def alternatingBudgets : Bool := Id.run do
  let tab := table 15
  let layouts := Nat.factorial 51 / (6^17 * Nat.factorial 17)
  let data : List (Nat × Nat × Nat) := [
    (3,2678378616679807463117408993280000000,151),
    (13,3123497608859934006092532940800000000,201),
    (5,1241398391213180773409971470336000000,222),
    (11,1331760761431160763260684206080000000,256),
    (7,856989334266542996615969832960000000,268),
    (9,874240342400875784309322547200000000,280)]
  for (a,loss,guarantee) in data do
    let (count,gain) := shoreGain tab 17 a
    if count == 0 || gain * layouts ≤ (guarantee-1)*count*layouts + 50*loss*pairings 52 then
      return false
  return true

/-- The rooted component in these three additional certificates has seven triples. -/
def smallerAlternatingBudgets : Bool := Id.run do
  let tab := table 10
  let data : List (Nat × Nat × Nat) := [
    (33,28185821957610240000,1), (39,4265611875010496102400000,63),
    (45,1380523610006120005730304000000,157)]
  for (n,loss,guarantee) in data do
    let t := n/3
    let layouts := Nat.factorial n / (6^t * Nat.factorial t)
    let (count,gain) := shoreGain tab t 7
    if count == 0 || gain*layouts ≤ (guarantee-1)*count*layouts + (n-1)*loss*pairings (n+1) then
      return false
  return true

theorem smaller_alternating_budgets : smallerAlternatingBudgets = true := by native_decide

#print axioms smaller_alternating_budgets
theorem all_alternating_budgets : alternatingBudgets = true := by native_decide

#print axioms many_clean_repairs
#print axioms all_alternating_budgets

#print axioms density_survive
#print axioms all_budgets
#print axioms budget51
#print axioms protectedCounts
#print axioms protection_budget
end WildSieve.RepairDistribution
