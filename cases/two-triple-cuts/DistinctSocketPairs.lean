import Std

namespace WildNumber.DistinctSocketPairs

abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat

def rows : List Row := [
  (776,800,191582927380,6868035514743,1085718220885,20778660905847),
  (801,825,192494364773,7050170674690,1079201206341,20742161076873),
  (826,850,193397798352,7227484927708,1072929665364,20706895758735)
]

def intervalCheck : Nat → List Row → Bool
  | lo, [] => lo == 851
  | lo, (a,b,p,h,s,d)::rest =>
    (a == lo) && (a ≤ b) && (h+s+d < 150*p) && intervalCheck (b+1) rest

theorem checkedIntervals : rows.length = 3 ∧ intervalCheck 776 rows = true := by
  decide

/-- If the three distinct families have f=1,2,3 labels, their
multiplicities determine the shared-pair histogram's second moment. -/
theorem rootedMomentArithmetic (single double triple m p₁ p₂ p₃ : Nat)
    (distinct : single + double + triple = m)
    (labels : single + 2*double + 3*triple = 1275)
    (one : p₁ = 3*triple) (two : p₂ = 3*double)
    (all : p₁+p₂+p₃ = 1275) :
    p₂ + 3*p₃ + 6*double + 9*triple = 3825 ∧
    double + 2*triple + m = 1275 := by
  omega

end WildNumber.DistinctSocketPairs
