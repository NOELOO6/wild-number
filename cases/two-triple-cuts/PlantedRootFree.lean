import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

namespace WildPlantedRootFree

/-- Normalize the first oriented four-cycle as (0123). Its square gives the
omitted matching. A second oriented four-cycle must share either an outgoing
arc or a matching edge. -/
theorem no_common_clique (p : Fin 4 → Fin 4)
    (order : ∀ x, p (p (p (p x))) = x ∧ p (p x) ≠ x) :
    (∃ x, p x = x+1) ∨ (∃ x, p (p x) = x+2) := by
  revert order p
  set_option maxRecDepth 10000 in
    decide

/-- Every cyclic component with an exterior bridge port has at most as many
independent cycles as ordinary vertices. At equality, it consists of a loop. -/
theorem active_block (vertices edges : Nat)
    (port : 2*edges < 3*vertices) :
    edges+1 ≤ 2*vertices ∧ (edges+1=2*vertices → vertices=1) := by omega

/-- An unrooted j-block shore has j even; a rooted one has j odd. -/
theorem four_if_large (j r q : Nat) (root : r ≤ 1)
    (rank : j+2 ≤ 2*q+r) (large : 6 ≤ j) : 4 ≤ q := by omega

structure Fees where
  pair : Nat
  four : Nat
  three : Nat
  star : Nat
  doubleStar : Nat
  deriving Inhabited

private def bills : List Fees :=
  [⟨348,17178876,11832,487344,76025664⟩,
   ⟨607,80257905,38383,1848980,288440880⟩,
   ⟨1192,382383303,121734,7142374,1114210344⟩,
   ⟨475,19892985,13171,546140,85197840⟩,
   ⟨842,112594683,48559,2503711,390578916⟩,
   ⟨644,25942183,15400,657359,102548004⟩,
   ⟨1102,164363895,58223,3474351,541998756⟩,
   ⟨838,37689435,18469,818805,127733580⟩,
   ⟨1168,59585784,23089,1055240,164617440⟩]

def cost (v : Fees) : Nat :=
  (((v.pair*820 + v.three)*703 + v.four + v.star)*595 + v.doubleStar)

theorem exact_maximum : (bills.map cost).max? = some 692649984749 := by decide

theorem margin : 1000000*692649984749 + 24*350754275456200 <
    1999*350754275456200 := by decide

/-- Rows of the charge table are in (s,t) order, with s+2t≤4. -/
private def zeroDual := [0,3,5,7,8].map fun i => cost bills[i]!
private def upToOneDual := [0,1,3,4,5,6,7,8].map fun i => cost bills[i]!

theorem zero_dual_price : zeroDual.max? = some 446520450685 := by decide
theorem one_dual_price : upToOneDual.max? = some 502738620081 := by decide
theorem dense_margins :
    1000000*446520450685 + 725*350754275456200 < 1999*350754275456200 ∧
    1000000*502738620081 + 565*350754275456200 < 1999*350754275456200 := by decide

#print axioms dense_margins
#print axioms no_common_clique
#print axioms active_block
#print axioms four_if_large
#print axioms exact_maximum
#print axioms margin
end WildPlantedRootFree
