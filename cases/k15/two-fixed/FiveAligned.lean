import FiveTriples15
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace WildFiveAligned
open Finset

/-- The precise loss table for the three fixed-axis layouts, after aggregation
into five aligned and four displaced matching orbits. The last resource counts
the two exterior edge orbits between the displaced rings. -/
theorem profile_bound (a b c d e f g h i : Nat)
    (aligned : a + b + c + d + e = 5) (moved : f + g + h + i = 2)
    (between : a + b + h = 2) :
    1344*a + 2368*b + 2112*c + 1024*d + 2304*e + 2112*f + 1536*g + 960*h + 1920*i ≤ 15296 ∨
    1632*a + 3344*b + 2128*c + 1216*d + 1216*e + 1680*f + 2432*g + 9920*h + 2192*i ≤ 15296 ∨
    1728*a + 2624*b + 1568*c + 768*d + 1984*e + 2112*f + 2304*g + 2880*h + 2432*i ≤ 15296 := by
  have sh : h=0 ∨ h=1 ∨ h=2 := by omega
  have sb : b=0 ∨ b=1 ∨ b=2 := by omega
  have si : i=0 ∨ i=1 ∨ i=2 := by omega
  have sg : g=0 ∨ g=1 ∨ g=2 := by omega
  have sd : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  omega

/-- Counting relabelings lost by individual colors bounds the total number
lost, even if several colors obstruct the same partition. -/
theorem surviving {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    (bad : I → Finset G) (budget : Nat) (bound : ∑ i, (bad i).card ≤ budget) :
    Fintype.card G - budget ≤ (univ \ univ.biUnion bad).card := by
  have le : (univ.biUnion bad).card ≤ ∑ i, (bad i).card := card_biUnion_le
  have h := card_sdiff_add_card_inter (univ : Finset G) (univ.biUnion bad)
  simp only [univ_inter, card_univ] at h
  omega

open WildExact WildSieve WildSixBlocks
local instance (priority := 2000) {n : Nat} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- A palette may choose its family of partitions after inspecting its row
profile. Strictly fewer losses than relabelings certify the K15 wild number. -/
theorem exact_of_orbit_bound {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    (g : Coloring 15 15) (T : G → Fin 5 → Finset (Fin 16)) (bad : I → Finset G)
    (size : ∀ k i, (T k i).card = 3)
    (apart : ∀ k, Pairwise fun i j => Disjoint (T k i) (T k j))
    (cover : ∀ k, univ.biUnion (T k) = univ.erase (Fin.last 15))
    (one : ∀ k c i, Closed (mate (augment (by decide) g) c) (insert (Fin.last 15) (T k i)) →
      ∃ j, k ∈ bad j)
    (two : ∀ k c i j, i ≠ j → Closed (mate (augment (by decide) g) c) (T k i ∪ T k j) →
      ∃ h, k ∈ bad h)
    (loss : ∑ i, (bad i).card < Fintype.card G) : Exact g 10 := by
  classical
  have bound := surviving bad _ (le_refl _)
  have pos : 0 < (univ \ univ.biUnion bad).card := by omega
  obtain ⟨k,hk⟩ := card_pos.mp pos
  have avoid (j) : k ∉ bad j := fun h =>
    (mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
  exact exact_fifteen g (T k) (size k) (apart k) (cover k)
    (fun c i h => let ⟨j,hj⟩ := one k c i h; avoid j hj)
    (fun c i j ij h => let ⟨e,he⟩ := two k c i j ij h; avoid e he)

#print axioms exact_of_orbit_bound
#print axioms profile_bound
#print axioms surviving
end WildFiveAligned
