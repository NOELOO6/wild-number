import MaximalRoot

namespace WildNumber.OneRootSquare
open WildNumber.SquareColorings WildNumber.ManySquares WildNumber.ShortSpectrumBounds

theorem exactly_one_iff (g : G) (r : V) :
    rootSquares g r = 1 ↔ atVertex (blocks g) (fun _ => 1) r = 1274 := by
  classical
  have f := root_square_frequency g r
  rw [← root_square_count] at f
  change rootSquares g r + _ = _ at f
  have t := root_triple_charge g r
  omega

theorem parameter_cover (D X : ℕ) (hD : D ≤ 7*1275+1)
    (lo : 10*D + max ((117186+9)/10) ((117186-9*D+1)/2) ≤ X)
    (hi : X ≤ 10*D+117186) :
    D ≤ 8926 ∧ 58593 ≤ X ∧ X ≤ 206446 := by omega

open Lean Elab Term in
elab "oneSquareReceipt%" : term => do
  let some rows := parse (include_str "forest/one-root-square-margins.txt")
    | throwError "invalid one-square receipt"
  return toExpr rows

def data : List (List ℕ) := oneSquareReceipt%

theorem checked : data = [[0,8926,58593,206446,22300291901454,755464540224,21544742875719]] ∧
    22300291901454 ≥ 755464540224 + 21544742875719 + 84485511 := by decide

#print axioms exactly_one_iff
#print axioms parameter_cover
#print axioms checked
end WildNumber.OneRootSquare
