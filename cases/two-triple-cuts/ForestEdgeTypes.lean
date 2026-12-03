import Mathlib.Data.Nat.Basic
namespace WildSieve.ForestEdgeTypes

/-- Triangles are indexed by the number of high edges, from zero to three.
    The low wedges also pay for the triangle with one high edge. -/
theorem triangle_budget (z o t h low high degree : ℕ)
    (wedges : 3*z+o ≤ low*(degree-1)) (one : o ≤ 9*low)
    (two : t ≤ 9*low) (three : h ≤ 3*high) :
    3*(z+o+t+h) ≤ low*(degree-1) + 36*low + 9*(low+high) := by omega

/-- A redraw of at most ten of the original 51 colors adds at most 250
    new distinct rooted triples to the 425 Steiner blocks. -/
theorem ten_redraws (m r : ℕ) (hm : m ≤ 425+r*25) (hr : r ≤ 10) : m ≤ 675 := by omega

#print axioms triangle_budget
#print axioms ten_redraws
end WildSieve.ForestEdgeTypes
