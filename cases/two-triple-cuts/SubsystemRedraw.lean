import NearLongComponents
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WildSieve.SubsystemRedraw
open Finset

/-- Unchanged colors use the surviving Steiner blocks. A replacement internal
Steiner system exactly replaces the old internal block count. Exterior rows
have at most half the number of exterior vertices in each changed color. -/
theorem subsystem_cover {α ι : Type*} [DecidableEq α]
    (surviving inside current : Finset α) (colors : Finset ι) (outside : ι → Finset α)
    (n : Fin 52) (size : colors.card = n.val)
    (oldCount : surviving.card + inside.card = 425)
    (cover : current ⊆ (surviving ∪ inside) ∪ colors.biUnion outside)
    (row : ∀ c ∈ colors, (outside c).card ≤ (51-n.val)/2) :
    current.card ≤ 750 := by
  have bound := NearLongComponents.redraw_bound (surviving ∪ inside) current colors outside
    ((51-n.val)/2) cover row
  have kept := Finset.card_union_le surviving inside
  have numeric : ∀ k : Fin 52, k.val * ((51-k.val)/2) ≤ 325 := by decide
  have e := numeric n
  rw [size] at bound
  omega

/-- For each exterior edge only the two labels in the two one-factorizations
can occur. Their coincidence saves exactly one rooted triple. -/
theorem two_labels {E C : Type*} [DecidableEq C] (edges : Finset E) (f g : E → C) :
    (∑ e ∈ edges, ({f e, g e} : Finset C).card) + (edges.filter (fun e => f e = g e)).card =
      2*edges.card := by
  classical
  have each : ∀ e ∈ edges, ({f e, g e} : Finset C).card + (if f e = g e then 1 else 0) = 2 := by
    intro e _
    by_cases h : f e = g e <;> simp [h]
  have h := Finset.sum_congr rfl each
  simpa [Finset.sum_add_distrib, Finset.sum_boole, Nat.mul_comm] using h

#print axioms two_labels
#print axioms subsystem_cover
end WildSieve.SubsystemRedraw
