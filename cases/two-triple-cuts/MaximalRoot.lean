import ShortSpectrumBounds

namespace WildNumber.MaximalRoot
open WildNumber.SquareColorings WildNumber.ManySquares WildNumber.ShortSpectrumBounds

theorem square_free_at_iff (g : G) (r : V) :
    rootSquares g r = 0 ↔ atVertex (blocks g) (fun _ => 1) r = 1275 := by
  classical
  have f := root_square_frequency g r
  rw [← root_square_count] at f
  change rootSquares g r + _ = _ at f
  have t := root_triple_charge g r
  omega

theorem twelve_squares (g : G) (count : squareCount g ≤ 12) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r = 1275 := by
  obtain ⟨r,hr⟩ := minimum_square_root g
  exact ⟨r,(square_free_at_iff g r).mp (by omega)⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

open Lean Elab Term in
elab "maximalIntervals%" : term => do
  let some rows := parse (include_str "forest/maximal-root-margins.txt")
    | throwError "invalid maximal-density receipt"
  return toExpr rows

def data : List (List Nat) := maximalIntervals%
def cuts : List Nat := [0,16,32,56,80,128,224,320,512,672,832,1152,2232,4463,6694,8926]

/-- The rectangles are sorted by their first X coordinate. Ignore those
outside this D slab and extend the covered prefix with those that meet it. -/
def extend (a b next : Nat) : List Nat → Nat
  | [l,h,x,y,_,_,_] => if l≤a ∧ b≤h ∧ x≤next then max next (y+1) else next
  | _ => next

def slabsCovered : List Nat → Bool
  | a :: b :: rest =>
    a < b && 117300 + 10*(b-1) < data.foldl (extend a (b-1))
      (10*a + max 11730 ((117300-9*a+1)/2)) && slabsCovered (b::rest)
  | [_] => true
  | _ => false

def strict : List Nat → Bool
  | [l,h,x,y,score,p,s] => l≤h && x≤y && p+s<score
  | _ => false

theorem table_checked : data.length=156 ∧ data.all strict=true ∧
    cuts.head?=some 0 ∧ cuts.getLast?=some 8926 ∧ slabsCovered cuts=true := by decide

#print axioms square_free_at_iff
#print axioms twelve_squares
#print axioms table_checked
end WildNumber.MaximalRoot
