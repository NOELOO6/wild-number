import RootTripleCofaces
import SixSetFacets

namespace WildNumber.ClosedSixBudget
open Finset WildNumber.ManySquares WildNumber.SquareColorings WildNumber.RootTripleCofaces WildNumber.SixSetFacets
set_option maxRecDepth 16384

/-- The unrestricted palette and deletion supply the exact incidence and all
nine regional inequalities needed in the two-color price bounds. -/
theorem all_planes (g : G) (r : V) {p : Plane} (hp : p∈planes) :
    let ss := ordinarySixes g r
    let m := atVertex (blocks g) (fun _ => 1) r
    let t := fun s => (closingColors g s).card
    Fits p (114*m-22*1275) (∑ s ∈ ss, (t s-1))
      (∑ s ∈ ss, (t s).choose 2) (∑ s ∈ ss, (spoiledDivisions g r s).card) := by
  have eligible (s) (hs : s∈ordinarySixes g r) : s.card=6 ∧ r∉s ∧ (closingColors g s).Nonempty :=
    ⟨(mem_powersetCard.mp (mem_filter.mp hs).1).2, (mem_filter.mp hs).2⟩
  have count := total_incidence g r
  have eq : (∑ s∈ordinarySixes g r, (closingColors g s).card*(intrinsicTriples g r s).card) =
      114*atVertex (blocks g) (fun _ => 1) r-22*1275 := by omega
  simpa only [← eq] using regional g r (ordinarySixes g r) eligible hp

end WildNumber.ClosedSixBudget
#print axioms WildNumber.ClosedSixBudget.all_planes
