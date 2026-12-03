import Parity40
namespace WildHighDegree
open Score40
set_option maxHeartbeats 0

def survivors (row : Array Nat) := (Array.range blockers.size).filter
  (fun i => !(ruledOut row)[i]!)

/-- The five remaining profiles having one doubled root color whose other
    edge crosses between the interior triples admit only two catalogue entries. -/
theorem two_blockers : (Parity40.remaining.filter (fun r => cross r == 1)).size = 5 ∧
    (Parity40.remaining.filter (fun r => cross r == 1)).all
      (fun r => survivors r == #[68,88]) = true := by native_decide

def triples := (Array.range 512).filter (fun t => (BlockCatalogue.points t).size == 3)
def centerTriples := triples.filter (fun t => t.testBit 8)
def removed := centerTriples.filter (fun t => !(blockers[68]!).contains t)
def offCenter := (blockers[68]!).filter (fun t => !t.testBit 8)

theorem shape : centerTriples.size = 28 ∧ (blockers[68]!).size = 38 ∧
    offCenter.size = 12 ∧ removed = #[259,261] ∧
    (blockers[88]!).size = 28 ∧ centerTriples.all (blockers[88]!.contains ·) = true := by
  native_decide

/-- Other vertices in either omitted triple have small degree in blocker 68. -/
theorem hole_degrees : (#[0,1,2] : Array Nat).map (fun v =>
    ((blockers[68]!).filter (fun t => t.testBit v)).size) = #[5,8,8] := by
  native_decide

/-- Two degree-26 centers would already cover at least 45 triples: only
    seven triples of a nine-point set can contain both. -/
theorem common_centers : (Array.range 9).all (fun i => (Array.range 9).all fun j =>
    i == j || (triples.filter (fun t => t.testBit i && t.testBit j)).size == 7) = true := by
  native_decide
end WildHighDegree
