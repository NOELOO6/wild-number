import StarDraw

namespace WildSieve.TerminalContact
open Finset WildExact WildDeletion

variable {n k : ℕ}

private theorem spoke_ends {A : Finset (Fin n)} {x y : Fin n}
    (h : Touch (spokes A) x y) : x ∈ A ∧ y ∈ A := by
  have inside {u v : Fin n} (hv : (u,v) ∈ spokes A) : u ∈ A ∧ v ∈ A := by
    unfold spokes at hv
    split at hv
    next ne =>
      obtain ⟨b,hb,eq⟩ := mem_image.mp hv
      cases eq
      exact ⟨min'_mem _ _,(mem_erase.mp hb).2⟩
    next => simp at hv
  exact h.elim inside (fun e => (inside e).symm)

private theorem old_edge {g : Coloring n k} {w : Lines n} {A c x y}
    (e : Joined g w c x y) : Joined g (w ∪ spokes A) c x y := by
  rcases e with (e|e)|e
  · exact Or.inl (Or.inl (mem_union_left _ e))
  · exact Or.inl (Or.inr (mem_union_left _ e))
  · exact Or.inr e

private theorem old_path {g : Coloring n k} {w : Lines n} {A c x y}
    (p : Walk (Joined g w c) x y) : Walk (Joined g (w ∪ spokes A) c) x y :=
  Walk.mapInto id (fun _ _ e => .step (.stay _) (old_edge e)) p

private theorem within {g : Coloring n k} {w : Lines n} {A c x y}
    (hx : x ∈ A) (hy : y ∈ A) : Walk (Joined g (w ∪ spokes A) c) x y :=
  Walk.mapInto (E := Touch (w ∪ spokes A)) (F := Joined g (w ∪ spokes A) c) id (fun _ _ e => .step (.stay _) (Or.inl e))
    (in_star (fun _ h => mem_union_right w h) hx hy)

/-- Once every old component meets the prescribed terminals, drawing a star on
all terminals except z leaves at most two components, represented by z and a. -/
theorem two_representatives (g : Coloring n k) (w : Lines n) (A : Finset (Fin n))
    (z a : Fin n) (ha : a ∈ A) (c : Fin k)
    (reach : ∀ v, ∃ u ∈ insert z A, Walk (Joined g w c) v u) (v : Fin n) :
    Walk (Joined g (w ∪ spokes A) c) v z ∨ Walk (Joined g (w ∪ spokes A) c) v a := by
  obtain ⟨u,hu,path⟩ := reach v
  rcases mem_insert.mp hu with rfl|hu
  · exact Or.inl (old_path path)
  · exact Or.inr ((old_path path).join (within hu ha))

/-- For a prescribed singleton z the exact obstruction is that its old
component contains no other terminal. The same exterior can test each choice. -/
theorem connected_iff_contact (g : Coloring n k) (w : Lines n) (A : Finset (Fin n))
    (z a : Fin n) (ha : a ∈ A) (c : Fin k)
    (reach : ∀ v, ∃ u ∈ insert z A, Walk (Joined g w c) v u) :
    Connected (Joined g (w ∪ spokes A) c) ↔ ∃ u ∈ A, Walk (Joined g w c) z u := by
  constructor
  · intro all
    by_contra! no
    have step {i j : Fin n} (old : Walk (Joined g w c) z i)
        (edge : Joined g (w ∪ spokes A) c i j) : Walk (Joined g w c) z j := by
      rcases edge with (e|e)|e
      · rcases mem_union.mp e with h|h
        · exact old.step (Or.inl (Or.inl h))
        · exact (no i (spoke_ends (Or.inl h)).1 old).elim
      · rcases mem_union.mp e with h|h
        · exact old.step (Or.inl (Or.inr h))
        · exact (no i (spoke_ends (Or.inr h)).1 old).elim
      · exact old.step (Or.inr e)
    have follow {i : Fin n} (path : Walk (Joined g (w ∪ spokes A) c) z i) :
        Walk (Joined g w c) z i := by
      induction path with
      | stay => exact .stay _
      | step _ edge ih => exact step ih edge
    exact no a ha (follow (all z a))
  · rintro ⟨u,hu,path⟩
    have link : Walk (Joined g (w ∪ spokes A) c) z a := (old_path path).join (within hu ha)
    have via (v : Fin n) : Walk (Joined g (w ∪ spokes A) c) v a :=
      (two_representatives g w A z a ha c reach v).elim (fun h => h.join link) id
    exact fun v t => (via v).join (backwards (joined_symm g) (via t))

#print axioms two_representatives
#print axioms connected_iff_contact
end WildSieve.TerminalContact
