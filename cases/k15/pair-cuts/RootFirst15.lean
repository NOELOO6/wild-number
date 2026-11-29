import Mathlib.Data.Finset.Card

namespace RootFirst15

/-- Three times the lower bound for the number of partitions avoiding every
    rooted triple, from the first three inclusion-exclusion terms. -/
def rootLower (m : Nat) : Int :=
  let e := 105 - m
  3 * (1401400 - 15400 * (m : Int)) +
    5 * (62 * ((5250 - 100 * e : Nat) : Int) + 2 * ((8190 - 282 * e : Nat) : Int))

/-- Number of avoiding partitions of a nine-set, bounded by two moments.
    Balance the vertex degrees with total 3v; each pair has degree at most 3. -/
def nineUpper (v : Nat) : Int :=
  let k : Int := (3*v)/9
  let r : Int := (3*v)%9
  let n : Int := v
  min 280 (280 - 10*n + (n*(n-1) - 9*k*(k-1) - 2*r*k + 6*n)/2)

def intercept (m x y : Nat) : Int := Id.run do
  let mut best : Int := 0
  for h in [0:21] do
    for v in [0:25] do
      if h+v ≤ 24 && 24 ≤ h+v+(105-m) then
        best := max best (((10-(h+1)/2 : Nat) : Int) * nineUpper v +
          ((x*h+y*v : Nat) : Int))
  return best

def failures (m x y : Nat) : Int :=
  let inside := 24*(m : Int)-420
  let outside := 120*(m : Int)-inside
  525*intercept m x y - x*inside - y*outside

def upper (m : Nat) := min (failures m 83 52) (failures m 85 60)

private def row (i : Nat) : Bool :=
  let m := 35+i
  decide (3*354200 ≤ rootLower m ∧ 6*20300 ≤ 2*rootLower m-3*upper m)

theorem all_rows : (List.range 71).all row = true := by native_decide

theorem numerical_bounds (m : Nat) (lo : 35 ≤ m) (hi : m ≤ 105) :
    3*354200 ≤ rootLower m ∧ 6*20300 ≤ 2*rootLower m-3*upper m := by
  have h := List.all_eq_true.mp all_rows (m-35) (List.mem_range.mpr (by omega))
  have eq : 35+(m-35) = m := by omega
  simpa [row, eq] using h

/-- A partition with two or more failures contributes at least two to the
    total. The two incidence estimates therefore imply the layout count. -/
theorem near_count (m : Nat) (lo : 35 ≤ m) (hi : m ≤ 105)
    (clear good total : Int) (hc : rootLower m ≤ 3*clear)
    (ht : total ≤ upper m) (charge : 2*(clear-good) ≤ total) : 20300 ≤ good := by
  have h := (numerical_bounds m lo hi).2
  omega

end RootFirst15
