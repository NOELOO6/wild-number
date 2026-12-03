import Std

namespace WildNumber.GroupedSocketBands

abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev Slab := Nat × Nat × Nat × Nat

def rows : List Row := [
  (976,1000,0,2342,41607,109370,26520762790830,922248053211,25598109010324),
  (976,1000,2343,4686,54494,132810,26859226371726,949940468464,25909268101736),
  (976,1000,4687,7029,67386,156240,26986202196576,974383837554,26011793272946),
  (976,1000,7030,9373,80272,179680,26987886917124,996537249785,25991336521883)
]

def slabs : List Slab := [
  (976,1000,0,2342),
  (976,1000,2343,4686),
  (976,1000,4687,7029),
  (976,1000,7030,9373)
]

def xLo : Row → Nat
  | (_,_,_,_,x,_,_,_,_) => x

def insertRow (r : Row) : List Row → List Row
  | [] => [r]
  | x::xs => if xLo r ≤ xLo x then r::x::xs else x::insertRow r xs

def sortedRows := rows.foldr insertRow []

def margin : Row → Bool
  | (_,_,_,_,_,_,p,s,j) => s+j < p

def advance (a b d e pos : Nat) : Row → Nat
  | (aa,bb,dd,ee,x,y,_,_,_) =>
    if aa=a ∧ bb=b ∧ dd≤d ∧ e≤ee ∧ x≤pos then max pos (y+1) else pos

def coversX : Slab → Bool
  | (a,b,d,e) =>
    let h := 114*a-22*1275
    let lo := 10*d + max ((h+9)/10) ((h-9*d+1)/2)
    let hi := 10*e + 114*b-22*1275
    hi < sortedRows.foldl (advance a b d e) lo

def duplicateBound (a : Nat) := 7*1275+min 1275 (3*(1275-a)/2)

def complete : Nat → Nat → List Slab → Bool
  | a, d, [] => a == 1001 ∧ d == 0
  | a, d, ((aa,b,dd,e) :: rest) =>
    a==aa && a≤b && d==dd && d≤e && e≤duplicateBound a &&
    if e==duplicateBound a then complete (b+1) 0 rest else complete a (e+1) rest

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem checkedCover :
    complete 976 0 slabs = true ∧ slabs.all coversX = true ∧ rows.all margin = true := by
  decide

/-- A family of six-sets loses at least half its labeled rooted incidences. -/
theorem oneLoss {t a e : Nat} (positive : 1 ≤ t) (atMostFive : t ≤ 5)
    (triples : a ≤ 20) (spoiled : a ≤ 2*e) :
    t*a ≤ 2*(10*(t-1)+e) := by
  have ht : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases ht with h|h|h|h|h <;> subst t <;> omega

/-- Localizing the known global loss gives strict bounds on clean subdivisions. -/
theorem localize {raw clean localLoss outsideLoss totalLoss outsideInc : Int}
    (subdivisions : 10*raw = clean + localLoss)
    (loss : localLoss+outsideLoss=totalLoss)
    (price : outsideInc ≤ 2*outsideLoss) :
    20*raw-2*totalLoss+outsideInc ≤ 2*clean := by omega

/-- Ordinary six-cycle multiplicity also constrains the total lost subdivisions. -/
theorem localSixCycles {t e a : Nat} (positive : 1≤t) (atMostFive : t≤5)
    (unusedEdges : a+3*t≤15) (spoiled : a≤2*e) :
    t*a + 5*(t-1) + 3*t*(t-1) ≤ 2*(10*(t-1)+e) := by
  have ht : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases ht with h|h|h|h|h <;> subst t <;> omega

end WildNumber.GroupedSocketBands
