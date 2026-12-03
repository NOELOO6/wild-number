import DrawingCheck
import Endpoint750

namespace WildSieve.Endpoint950
open Finset WildExact WildDeletion EdgeWalk WildCuts.OneExtra.CoreTest

/-- The midpoint coloring on the cyclic core of size 25, with the two
exterior factorizations from the shifted construction at 750. -/
def paint (x y : Fin 52) : Fin 51 :=
  if x.val < 25 ∧ y.val < 25 then Fin.ofNat' 51 ((13*(x.val+y.val))%25)
  else Endpoint750.completedEntry x y

def completion : Coloring 52 51 where
  paint := paint
  symm := by native_decide
  proper := by native_decide

def coloring := restrict completion

theorem named_by_missing : ∀ x y : Fin 51, x ≠ y → coloring.paint x y ≠ x := by
  native_decide

def rooted : Finset (Finset (Fin 51)) :=
  ((univ : Finset (Fin 51 × Fin 51)).filter (fun e => e.1 < e.2)).image
    (fun e => {e.1,e.2,coloring.paint e.1 e.2})

theorem rooted_count : rooted.card = 950 := by native_decide

private def triples : List (Fin 51 × Fin 51 × Fin 51) :=
  [(0,1,18),(2,14,35),(3,17,31),(4,7,9),(5,26,28),
   (6,42,50),(8,11,16),(10,12,37),(13,27,44),(15,23,40),
   (19,29,49),(20,34,45),(21,33,46),(22,41,47),(24,32,48),
   (25,36,38),(30,39,43)]

def drawing : List (Edge 51) := triples.flatMap fun (a,b,c) => [(a,b),(a,c)]

theorem exactly_34 : Exact coloring 34 := by
  apply winner coloring (by decide) drawing <;> native_decide

theorem even_exactly_34 : Exact completion 34 := by
  apply exact_of_upper _ (fun _ => even_lower (by decide) completion)
  apply upper_from_deletion
  obtain ⟨w,legal,size,paths⟩ := exactly_34.1
  exact ⟨w,legal,size.le,paths⟩

#print axioms rooted_count
#print axioms exactly_34
#print axioms even_exactly_34
end WildSieve.Endpoint950
