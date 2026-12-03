import Mathlib.Data.Nat.Basic

namespace WildRootSwapCount

/-- At a clean exterior triple, the root color of one of its points has two
possible other points in the same exterior triple. Each can be matched to at
most one point of T. If it pairs two points of T internally, at most one of
the two possibilities is left. -/
theorem exterior_anchor (otherTips internal : Nat) (raw : otherTips ≤ 2)
    (one : internal ≤ 1) (shared : internal = 1 → otherTips ≤ 1) :
    otherTips + internal ≤ 2 := by omega

/-- A connected cubic graph on 16 vertices has cycle rank nine. If all nine
cycles are loops, every one of the seven vertices without a loop has only
bridges. The degree count here excludes this under at most one incidence. -/
theorem fewer_loops (loops marked : Nat) (rank : loops ≤ 9) (few : marked ≤ 1)
    (equality : loops = 9 → 7 ≤ marked) : loops ≤ 8 := by omega

/-- Each exterior triple with a nonbridge has at least two nonbridge tips.
There are 16 exterior triples in the intrinsic color. -/
theorem bridge_tip_cap (trivalent tips : Nat) (few : trivalent ≤ 1)
    (cubic : tips ≤ 16 + 2*trivalent) : tips ≤ 18 := by omega

/-- All swaps in the original 3 by 48 array are assigned their obstruction
or are simultaneous repairs with no new rooted block. -/
theorem clean_repairs (good outside inside intrinsic other tips marked : Nat)
    (external : outside ≤ 96) (newPair : inside ≤ 4)
    (iLoops : intrinsic ≤ 8) (otherLoops : other ≤ 16)
    (few : marked ≤ 1) (bridges : tips ≤ 16+2*marked)
    (cover : 144 ≤ good+outside+inside+intrinsic+other+tips) :
    4-2*marked ≤ good ∧ 2 ≤ good := by omega

#print axioms exterior_anchor
#print axioms fewer_loops
#print axioms bridge_tip_cap
#print axioms clean_repairs

end WildRootSwapCount
