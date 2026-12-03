import MaximalRoot

namespace WildNumber.SquareBudgetTables
open WildNumber.SquareColorings WildNumber.ManySquares WildNumber.ShortSpectrumBounds
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Unless the global 250-square theorem already applies, a coloring in
the high-density family has its minimum at a root in the three checked bands. -/
theorem high_density_choice (g : G)
    (h : ∀ v, 1251 ≤ atVertex (blocks g) (fun _ => 1) v) :
    squareCount g ≤ 250 ∨ ∃ r, let m := atVertex (blocks g) (fun _ => 1) r
      1251 ≤ m ∧ m ≤ 1261 ∧ squareCount g ≤ 13*(3*(1275-m)/2) ∧
        1275-m ≤ rootSquares g r ∧ 2*rootSquares g r ≤ 3*(1275-m) := by
  by_cases cap : squareCount g ≤ 250
  · exact Or.inl cap
  · obtain ⟨r,_,count,lo,hi⟩ := select_minimum_density g
    refine Or.inr ⟨r,h r,?_,count,lo,hi⟩
    omega

open Lean Elab Term in
elab "squareBudgetData%" label:str : term => do
  let input ← match label.getString with
    | "square" => pure (include_str "forest/square-budget-margins.txt")
    | "density" => pure (include_str "forest/density-budget-margins.txt")
    | _ => throwError "unknown square certificate"
  let some result := parse input | throwError "invalid interval data"
  return toExpr result

def squareData : List (List Nat) := squareBudgetData% "square"
def densityData : List (List Nat) := squareBudgetData% "density"

def inSlab (m d : Nat) : List Nat → Bool
  | a::_::b::_ => m==a && d==b
  | _ => false

def sequence (a d e : Nat) : Nat → List (List Nat) → Bool
  | next,[] => next == 114*(a+4)-22*1275+10*e+1
  | next,[lo,hi,dl,dh,x,y,mass,upper,same]::rest =>
    lo==a && hi==a+4 && dl==d && dh==e && next==x && x≤y &&
      upper+same<mass && sequence a d e (y+1) rest
  | _,_ => false

def checkBand (budget a : Nat) (rows : List (List Nat)) : Bool :=
  let q := min (budget/13) (3*(1275-a)/2)
  let endD := 7*1275+q+1
  let h := 114*a-22*1275
  (List.range 4).all fun part =>
    let d := endD*part/4
    let e := endD*(part+1)/4-1
    sequence a d e (10*d+max ((h+9)/10) ((h-9*d+1)/2)) (rows.filter (inSlab a d))

theorem square_checked : squareData.length=444 ∧
    [1256,1261,1266,1271].all (fun a => checkBand 250 a squareData)=true := by decide

theorem density_checked : densityData.length=331 ∧
    [1251,1256,1261].all (fun a => checkBand (13*(3*(1275-a)/2)) a densityData)=true := by decide

#print axioms high_density_choice
#print axioms square_checked
#print axioms density_checked
end WildNumber.SquareBudgetTables
