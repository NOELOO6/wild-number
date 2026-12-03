import RootSquareIncidence

namespace WildNumber.ShortSpectrumBounds
open WildNumber.SquareColorings WildNumber.ManySquares
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- A minimum-square vertex fits in the four checked design intervals.
The number D of extra ordinary six-set labels is at most the number of
alternating six-cycles, so the last inequality also bounds D. -/
theorem choose_budget_root (g : G) (six : Nat) (budget : squareCount g + six ≤ 250) :
    ∃ r, let q := rootSquares g r
         let m := atVertex (blocks g) (fun _ => 1) r
         1256 ≤ m ∧ m ≤ 1275 ∧ q ≤ 19 ∧ 2*q ≤ 3*(1275-m) ∧
           six + 13*(1275-m) ≤ 250 := by
  classical
  obtain ⟨r,hr⟩ := minimum_square_root g
  refine ⟨r,?_⟩
  dsimp only
  have freq := root_square_frequency g r
  rw [← root_square_count] at freq
  change rootSquares g r + _ = _ at freq
  have triple := root_triple_charge g r
  have total := rooted_excess_identity (blocks g) (labels g)
    (fun s hs => (multiplicity g s hs).1) r
  rw [total_labels] at total
  omega

/-- The catalog bounds 2M₂+3b≥420 on each blocked connected frame.
The expected blocked-triple count is 84(P₉−P₆). -/
theorem mixed_moment (p₉ p₆ moment bad : Int)
    (count : bad = 84*(p₉-p₆)) (blocked : 420*p₉ ≤ 2*moment+3*bad) :
    84*p₉+126*p₆ ≤ moment := by omega

def parse (s : String) : Option (List (List Nat)) :=
  ((s.splitOn "\n").filter (· != "")).mapM (fun line => (line.splitOn " ").mapM String.toNat?)

abbrev Band := Nat × Nat
def minBands : List Band := [(1256,1260),(1261,1265),(1266,1270),(1271,1275)]
def freeBands : List Band := [(0,2231),(2232,4462),(4463,6693),(6694,8925)]

def minCover (a b : Nat) : Nat → List (List Nat) → Bool
  | next,[] => next == 114*b-22*1275+10*(250-13*(1275-b))+1
  | next,[lo,hi,budget,q,d,x,y,score,base,slope,extra,same] :: tail =>
      lo==a && hi==b && budget==250 && q==min 19 (3*(1275-a)/2) &&
      d==250-13*(1275-b) && next==x && x≤y &&
      1275*(base+same)+250*slope+q*extra < 1275*score && minCover a b (y+1) tail
  | _,_ => false

def freeCover (a b : Nat) : Nat → List (List Nat) → Bool
  | next,[] => next==117300+10*b+1
  | next,[lo,hi,x,y,score,p,s] :: tail =>
      lo==a && hi==b && next==x && x≤y && p+s<score && freeCover a b (y+1) tail
  | _,_ => false

def minCheck (rows : List (List Nat)) : Bool :=
  rows.length == 152 && minBands.all fun (a,b) =>
    minCover a b ((114*a-22*1275+1)/2) (rows.filter fun row => row.head? == some a)

def freeCheck (rows : List (List Nat)) : Bool :=
  rows.length == 80 && freeBands.all fun (a,b) =>
    freeCover a b (10*a+max 11730 ((117300-9*a+1)/2)) (rows.filter fun row => row.head? == some a)

/- Parse the decimal files during elaboration. The resulting lists of literals
are kernel data; both interval computations below reduce on those literals. -/
open Lean Elab Term in
elab "spectrumData%" key:str : term => do
  let src ← match key.getString with
    | "minimum" => pure (include_str "forest/minimum-root-margins.txt")
    | "squarefree" => pure (include_str "forest/squarefree-root-margins.txt")
    | _ => throwError "unknown spectrum table"
  let some rows := parse src | throwError "invalid natural number in interval table"
  return toExpr rows

def minimumData : List (List Nat) := spectrumData% "minimum"
def squarefreeData : List (List Nat) := spectrumData% "squarefree"

theorem minimum_checked : minCheck minimumData = true := by decide
theorem squarefree_checked : freeCheck squarefreeData = true := by decide

#print axioms choose_budget_root
#print axioms minimum_checked
#print axioms squarefree_checked
end WildNumber.ShortSpectrumBounds
