import DrawingCheck
import MatchingModel

namespace WildGroups.Examples
open WildExact WildDeletion WildCuts.OneExtra

/-- Label a point of the five-by-five plane by its two base-five digits.
The color label is the coordinatewise sum of the endpoints. -/
def sum25 (x y : Fin 25) : Fin 25 :=
  ⟨(x.val%5+y.val%5)%5+5*((x.val/5+y.val/5)%5), by omega⟩

def plane : Coloring 25 25 where
  paint := sum25
  symm := by native_decide
  proper := by native_decide

def planeLines : List (EdgeWalk.Edge 25) :=
  [(0,3),(0,16),(2,4),(2,9),(5,17),(5,19),(7,13),(7,14),(8,18),(8,22),
   (10,12),(10,21),(15,20),(15,23),(1,6),(1,11),(1,24)]

theorem plane_exact : Exact plane 17 :=
  CoreTest.winner plane (by decide) planeLines (by native_decide) (by native_decide)
    (by native_decide)

/-- Nonzero five-bit vectors have ordinary labels zero through thirty.
The color of two distinct vectors is their nonzero binary sum. -/
def vectorColor (x y : Fin 31) : Fin 31 :=
  ⟨(((x.val+1) ^^^ (y.val+1))-1)%31, Nat.mod_lt _ (by decide)⟩

def binary : Coloring 31 31 where
  paint := vectorColor
  symm := by native_decide
  proper := by native_decide

def binaryLines : List (EdgeWalk.Edge 31) :=
  [(0,11),(0,28),(1,5),(1,21),(2,16),(2,27),(3,13),(3,29),(4,7),(4,26),
   (8,19),(8,25),(10,15),(10,30),(12,18),(12,24),(14,17),(14,20),
   (6,9),(6,22),(6,23)]

theorem binary_exact : Exact binary 21 :=
  CoreTest.winner binary (by decide) binaryLines (by native_decide) (by native_decide)
    (by native_decide)

theorem restore {n b : Nat} (odd : n%2=1) (hn : 3≤n) (g : Coloring n n)
    (val : b=(2*n+2)/3) (h : Exact g b) : Exact (augment odd g) b := by
  apply exact_of_upper
  · apply upper_from_deletion
    rw [restrict_augment]
    obtain ⟨w,leg,size,pass⟩ := h.1
    exact ⟨w,leg,size.le,pass⟩
  · subst b
    exact fun _ => even_lower (by omega) _

theorem plane_even : Exact (augment (by decide) plane) 17 :=
  restore _ (by decide) plane rfl plane_exact

theorem binary_even : Exact (augment (by decide) binary) 21 :=
  restore _ (by decide) binary rfl binary_exact

#print axioms plane_exact
#print axioms binary_exact
#print axioms plane_even
#print axioms binary_even
end WildGroups.Examples
