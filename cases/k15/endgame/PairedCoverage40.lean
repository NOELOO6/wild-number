import PairedExact40
namespace WildPairedCoverage
open WildPairedExact WildTwoCenters

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certificates := lines (include_str "paired-certificates.txt")
def bundle (k kind : Nat) := certificates.filterMap fun r =>
  if r[0]! == (k : Int) && r[1]! == (kind : Int) then some (r.extract 2 r.size) else none

def verified (k : Nat) := verifyFrame k (bundle k 2) (bundle k 3) (bundle k 9)
theorem all_paired_splits : (ran 20).all verified = true := by native_decide
#print axioms all_paired_splits
end WildPairedCoverage
