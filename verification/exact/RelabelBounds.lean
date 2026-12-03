import ExactModel

namespace WildExact
open Finset WildDeletion

variable {n k b : Nat}

/-- Moving the vertices by p and the color names by q preserves the upper
bound on the number of legal wild edges. Edges are put in increasing
endpoint order after moving them. -/
theorem upper_of_relabel (g h : Coloring n k) (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin k))
    (colors : ∀ a d, a ≠ d → g.paint (p a) (p d) = q (h.paint a d)) (upper : Upper h b) :
    Upper g b := by
  obtain ⟨w,legal,cost,win⟩ := upper
  let line (e : Fin n × Fin n) := (min (p e.1) (p e.2),max (p e.1) (p e.2))
  let W := w.image line
  have sent {a d : Fin n} (he : (a,d) ∈ w) : Touch W (p a) (p d) := by
    have inside : line (a,d) ∈ W := mem_image_of_mem line he
    by_cases z : p a ≤ p d
    · exact .inl (by simpa [line,min_eq_left z,max_eq_right z] using inside)
    · exact .inr (by simpa [line,min_eq_right (le_of_not_ge z),max_eq_left (le_of_not_ge z)] using inside)
  refine ⟨W,?_,card_image_le.trans cost,?_⟩
  · intro e he
    obtain ⟨⟨a,d⟩,inw,rfl⟩ := mem_image.mp he
    have ne := p.injective.ne (legal _ inw).ne
    change min (p a) (p d) < max (p a) (p d)
    rcases lt_or_gt_of_ne ne with lt|gt
    · simpa only [min_eq_left lt.le,max_eq_right lt.le] using lt
    · simpa only [min_eq_right gt.le,max_eq_left gt.le] using gt
  intro c x y
  obtain ⟨u,rfl⟩ := p.surjective x
  obtain ⟨v,rfl⟩ := p.surjective y
  obtain ⟨t,rfl⟩ := q.surjective c
  apply Walk.mapInto p _ (win t u v)
  intro a d join
  apply Walk.step (.stay _)
  rcases join with (l|r)|⟨ne,eq⟩
  · exact .inl (sent l)
  · exact .inl (sent r).symm
  · exact .inr ⟨p.injective.ne ne,(colors a d ne).trans (congrArg q eq)⟩

theorem upper_iff_relabel (g h : Coloring n k) (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin k))
    (colors : ∀ a d, a ≠ d → g.paint (p a) (p d) = q (h.paint a d)) :
    Upper g b ↔ Upper h b := by
  refine ⟨upper_of_relabel h g p.symm q.symm ?_,upper_of_relabel g h p q colors⟩
  intro a d ne
  apply q.injective
  simpa only [Equiv.apply_symm_apply] using (colors (p.symm a) (p.symm d) (p.symm.injective.ne ne)).symm

#print axioms upper_iff_relabel
end WildExact
