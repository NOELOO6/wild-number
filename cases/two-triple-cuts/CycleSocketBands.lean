import Std

namespace WildNumber.CycleSocketBands

abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def rows : List Row := [
  (851,875,0,4780,187172812873,1025415592049,27045553094106),
  (851,875,4781,9561,186147442067,1066918807993,26853427102562),
  (876,900,0,4761,187652104524,1018114088055,27129689094396),
  (876,900,4762,9523,186868314741,1059621667689,26969809615308),
  (901,925,0,2370,183717798833,984290240826,26573374793129),
  (901,925,2371,4742,184643693867,1009185381859,26687358421913),
  (901,925,4743,7114,184374774049,1030904859384,26625184932116),
  (901,925,7115,9486,183505876229,1050763188283,26473915661086)
]

def box : Row → Nat × Nat × Nat × Nat
  | (a,b,d,e,_,_,_) => (a,b,d,e)

def margin : Row → Bool
  | (_,_,_,_,p,s,j) => s+j < 150*p

def duplicateBound (lo : Nat) : Nat :=
  7*1275 + min 1275 (3*(1275-lo)/2)

def bands (a b : Nat) : List (Nat × Nat × Nat × Nat) :=
  [(a,b,0,duplicateBound a/2),(a,b,duplicateBound a/2+1,duplicateBound a)]

def quarters (a b : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range 4).map fun k => (a,b,(duplicateBound a+1)*k/4,(duplicateBound a+1)*(k+1)/4-1)

theorem checkedIntervals :
    rows.map box = bands 851 875 ++ bands 876 900 ++ quarters 901 925 ∧ rows.all margin = true := by
  decide

theorem sixMultiplicity (t : Nat) (positive : 0 < t) (bound : t ≤ 5) :
    2*(t-1) ≤ t*(t-1) ∧ t*(t-1) ≤ 5*(t-1) := by
  have cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases cases with h|h|h|h|h <;> subst t <;> decide

end WildNumber.CycleSocketBands
