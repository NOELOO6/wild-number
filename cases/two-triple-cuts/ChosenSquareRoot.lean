import SquareBudgetTables

set_option maxRecDepth 16384
namespace WildNumber.ChosenSquareRoot
open Finset WildNumber.ManySquares WildNumber.SquareColorings
open WildNumber.SquareBudgetTables WildNumber.ShortSpectrumBounds

/-- A root of largest square incidence prices the global square count using
its exact local count, including triples that receive three matching labels. -/
theorem select_maximum_squares (g : G) :
    ∃ r, let m := atVertex (blocks g) (fun _ => 1) r
         let q := rootSquares g r
         (∀ v, rootSquares g v ≤ q) ∧ squareCount g ≤ 13*q ∧
           1275-m ≤ q ∧ 2*q ≤ 3*(1275-m) := by
  classical
  obtain ⟨r, _, best⟩ := (univ : Finset V).exists_max_image (rootSquares g) univ_nonempty
  have all := sum_le_sum (s := (univ : Finset V)) (fun x hx => best x hx)
  have count := count_four_times (blocks g) (four g) (fun s => (labels g s).choose 2)
  change (∑ x : V, rootSquares g x) = 4 * squareCount g at count
  rw [count] at all
  simp at all
  have freq := root_square_frequency g r
  rw [← root_square_count] at freq
  change rootSquares g r + _ = _ at freq
  have triple := root_triple_charge g r
  have cap := rooted_excess_identity (blocks g) (labels g) (fun s hs => (multiplicity g s hs).1) r
  rw [total_labels] at cap
  exact ⟨r, fun x => best x (mem_univ _), by omega, by omega, by omega⟩

/-- Only the interior interval can obstruct a proof by maximum-square
selection. The high end is covered by the same global square bound used
for a minimum-density root. -/
theorem maximum_root_ranges (g : G) :
    squareCount g ≤ 250 ∨ ∃ r, let m := atVertex (blocks g) (fun _ => 1) r
      (∀ v, rootSquares g v ≤ rootSquares g r) ∧ squareCount g ≤ 13*rootSquares g r ∧
      (m ≤ 1050 ∨ (1051 ≤ m ∧ m ≤ 1225) ∨
       (1226 ≤ m ∧ m ≤ 1261 ∧ squareCount g ≤ 13*(3*(1275-m)/2))) := by
  by_cases small : squareCount g ≤ 250
  · exact Or.inl small
  · obtain ⟨r,best,budget,_,coupled⟩ := select_maximum_squares g
    refine Or.inr ⟨r,best,budget,?_⟩
    dsimp only at *
    omega

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open Lean Elab Term in
elab "regionalRootData%" : term => do
  let some data := parse (include_str "forest/chosen-root-1226-margins.txt")
    | throwError "invalid chosen-root receipt"
  return toExpr data

def rows : List (List Nat) := regionalRootData%

def cover : Nat → Nat → List (List Nat) → Bool
  | x, stop, [] => stop < x
  | x, stop, [a,b,d,e,first,last,mass,u,s] :: rest =>
      a==1226 && b==1250 && d≤e && first==x && first≤last && u+s<mass && cover (last+1) stop rest
  | _, _, _ => false

def checkParts : Bool := (List.range 4).all fun part =>
  let count := 7*1275+3*(1275-1226)/2+1
  let d := count*part/4
  let e := count*(part+1)/4-1
  let h := 114*1226-22*1275
  let selected := rows.filter fun row => row[2]? == some d && row[3]? == some e
  cover (10*d+max ((h+9)/10) ((h-9*d+1)/2)) (10*e+114*1250-22*1275) selected

theorem checked : rows.length=62 ∧ checkParts=true := by decide

#print axioms select_maximum_squares
#print axioms maximum_root_ranges
#print axioms checked
end WildNumber.ChosenSquareRoot
