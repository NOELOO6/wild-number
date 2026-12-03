import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace WildNumber.HamiltonianPairs

abbrev Row := Nat × Nat × Nat × Nat × Nat

def rows : List Row := [
  (58650,60482,145774658187,21125624190719,726940467500),
  (60483,62315,145920230582,21136761314661,727491346727),
  (62316,64148,146069125758,21151202920327,728165656409),
  (64149,65981,146213943846,21156898583512,728517521452),
  (65982,67814,146354141718,21162993212786,728904825370),
  (67815,69647,146493768524,21169325778177,729306979348),
  (69648,71480,146633316224,21174871541899,729648692881),
  (71481,73312,146774172597,21180468890694,729992644752),
  (73313,76978,146281531312,21192054675352,730686407663),
  (76979,80644,146560572891,21203024952319,731389550621),
  (80645,84310,146838605988,21214010499627,732095045543),
  (84311,87975,147116188132,21221536879788,732543203746),
  (87976,91641,147393610484,21223060085612,732543203746),
  (91642,95307,147671567611,21224596250519,732543203746),
  (95308,102638,146685805137,21227707375762,732543203746),
  (102639,109969,147242307738,21230712761426,732543203746),
  (109970,117300,147797081415,21231099901212,732543203746)
]

def intervalCheck : Nat → List Row → Bool
  | lo, [] => lo == 117301
  | lo, (a,b,p,d,s)::rest =>
    (a == lo) && (a ≤ b) && (d+s+13634000000 ≤ 150*p) && intervalCheck (b+1) rest

/-- The outward-rounded charges and connected frame lower bounds use the
same probability unit of 10⁻¹². The intervals cover every admissible X. -/
theorem checkedIntervals : rows.length = 17 ∧ intervalCheck 58650 rows = true := by
  decide

/-- A strict bound on the total pair moment implies that some connected
frame has a winning subdivision, given the blocker threshold of 150. -/
theorem existsWinner {ι : Type*} [DecidableEq ι] (frames : Finset ι)
    (cost : ι → Nat) (wins : ι → Prop)
    (blocked : ∀ i ∈ frames, ¬wins i → 150 ≤ cost i)
    (moment : ∑ i ∈ frames, cost i < frames.card * 150) :
    ∃ i ∈ frames, wins i := by
  by_contra none
  have low : ∀ i ∈ frames, 150 ≤ cost i := by
    intro i hi
    exact blocked i hi (fun good => none ⟨i, hi, good⟩)
  have hsum := Finset.sum_le_sum low
  have scaled : frames.card * 150 ≤ ∑ i ∈ frames, cost i := by simpa using hsum
  exact (not_lt_of_ge scaled) moment

end WildNumber.HamiltonianPairs
