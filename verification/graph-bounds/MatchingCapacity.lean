import Mathlib.Data.Fintype.Powerset

namespace WildMatching
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Points of the selected vertex set whose partner has still to be supplied. -/
def waiting (f : V → V) (s : Finset V) := s.filter (fun v => f v ∉ s)

theorem partners_outside (f : V → V) (s : Finset V) :
    (waiting f s).image f ⊆ sᶜ := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2

theorem capacity {f : V → V} (hf : Function.Injective f) (s : Finset V) :
    (waiting f s).card ≤ sᶜ.card := by
  simpa only [Finset.card_image_of_injective _ hf] using
    Finset.card_le_card (partners_outside f s)

/-- At equality every further vertex has an edge of this color to a point
    in the selected set. This holds for every involutive matching partner. -/
theorem mandatory {f : V → V} (hf : Function.Involutive f) (s : Finset V)
    (sat : (waiting f s).card = sᶜ.card) {v : V} (hv : v ∉ s) : f v ∈ s := by
  have full : (waiting f s).image f = sᶜ := Finset.eq_of_subset_of_card_le
    (partners_outside f s) (by rw [Finset.card_image_of_injective _ hf.injective, sat])
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (full.symm ▸ Finset.mem_compl.mpr hv)
  simpa only [hf u] using (Finset.mem_filter.mp hu).1

end WildMatching
