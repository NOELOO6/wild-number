import Parity40
import Score42

namespace WildWinningProfiles
open Score39
/-- Each doubled kind uses one of three root or internal edges, or two
    of nine crossing edges. Thus every count fits in one base-five digit. -/
def key (r : Array Nat) := doubleTypes.foldr (fun i n => r[i]! + 5*n) 0

def rows := (Score40.rows40.filter fun r => !Parity40.remaining.contains r) ++
  ((#[41,42] : Array Nat).flatMap fun n => ((Score42.results n).filter
    (fun (r,t) => t == 2 || (n == 41 && r[4]!+r[6]! == 1) ||
      (n == 42 && r[4]!+r[6]! == 2))).map Prod.fst)
def keys := ((rows.flatMap fun r => #[key r,key (swapped r)]).toList.eraseDups.mergeSort (· ≤ ·)).toArray
def certificate : Array Nat := ((include_str "winning_profiles.inc").splitOn ",").toArray.map
  (fun w => w.trim.toNat!)

theorem certified : certificate = keys ∧ certificate.size = 281 := by native_decide
#print axioms certified
end WildWinningProfiles
