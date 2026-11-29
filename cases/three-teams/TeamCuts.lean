import Mathlib.Data.Finset.Card

namespace WildTeams
open Finset

/-- An invariant cut contains equally many vertices from two teams that
the color exchanges. Vertices in the third team may have any partners. -/
theorem exchanged_team_counts {V : Type*} [DecidableEq V]
    (f : V → V) (inv : Function.Involutive f) (B C S : Finset V)
    (forward : ∀ x ∈ B, f x ∈ C) (back : ∀ y ∈ C, f y ∈ B)
    (closed : ∀ x ∈ S, f x ∈ S) : (S ∩ B).card = (S ∩ C).card := by
  have he : (S ∩ B).image f = S ∩ C := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨xs, xb⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨closed x xs, forward x xb⟩
    · intro hy
      obtain ⟨ys, yc⟩ := mem_inter.mp hy
      exact mem_image.mpr ⟨f y, mem_inter.mpr ⟨closed y ys, back y yc⟩, inv y⟩
  rw [← he, card_image_of_injective _ inv.injective]

/-- A cut through rows of types (2,1,0), (0,2,1), (1,0,2) can contain
only a multiple of three such rows. Each transverse seed contributes equally. -/
theorem regular_rows_mod_three (u v w h : Nat)
    (eq : 2*u+w+h=2*v+u+h ∨ 2*v+u+h=2*w+v+h ∨ 2*w+v+h=2*u+w+h) :
    (u+v+w)%3=0 := by rcases eq with e|e|e <;> omega

/-- At team size five every smaller side of a cut uses at most two rows. -/
theorem five_only_seeds (u v w h : Nat) (small : u+v+w+h≤2)
    (eq : 2*u+w+h=2*v+u+h ∨ 2*v+u+h=2*w+v+h ∨ 2*w+v+h=2*u+w+h) :
    u+v+w=0 := by have := regular_rows_mod_three u v w h eq; omega

#print axioms exchanged_team_counts
#print axioms five_only_seeds
end WildTeams
