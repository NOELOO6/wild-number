import RootContraction

namespace WildExact
open Finset WildDeletion

variable {n : Nat}

/-- A vertex symmetry may simultaneously permute the colors. Only ordinary
edges enter the hypothesis. -/
def SymmetrySends (g : Coloring (n+1) n) (r s : Fin (n+1)) : Prop :=
  ∃ p : Equiv.Perm (Fin (n+1)), ∃ q : Equiv.Perm (Fin n), p r = s ∧
    ∀ a b, a ≠ b → g.paint (p a) (p b) = q (g.paint a b)

/-- Transfer a winning drawing on a relabeled completion when its free
vertex maps to the prescribed deletion. Edges are reordered when the
ordinary witness is extracted by contraction. -/
theorem upper_from_free_relabel (g h : Coloring (n+1) n) {w : Lines (n+1)}
    (win : Works h w) (ordinary : Fin n) {r : Fin (n+1)}
    (free : ∀ v, ¬ Touch w v r) (p : Equiv.Perm (Fin (n+1))) (q : Equiv.Perm (Fin n))
    (atRoot : p r = Fin.last n)
    (colors : ∀ a b, a ≠ b → g.paint (p a) (p b) = q (h.paint a b)) :
    Upper (restrict g) w.card := by
  let f := p.prodCongr p
  let W := w.map f.toEmbedding
  have sent (a b : Fin (n+1)) : Touch W (p a) (p b) ↔ Touch w a b := by
    change (f (a,b) ∈ w.map f.toEmbedding ∨ f (b,a) ∈ w.map f.toEmbedding) ↔ _
    simp [Touch]
  have works : Works g W := by
    intro c x y
    obtain ⟨d,rfl⟩ := q.surjective c
    obtain ⟨u,rfl⟩ := p.surjective x
    obtain ⟨v,rfl⟩ := p.surjective y
    apply Walk.mapInto p _ (win d u v)
    rintro a b (wild|⟨ne,col⟩)
    · exact .step (.stay _) (Or.inl ((sent _ _).mpr wild))
    · exact .step (.stay _) (Or.inr ⟨p.injective.ne ne,(colors _ _ ne).trans (congrArg q col)⟩)
  have idle (x : Fin n) : ¬ Touch W x.castSucc (Fin.last n) := by
    rw [← atRoot]
    obtain ⟨y,hy⟩ := p.surjective x.castSucc
    rw [← hy,sent]
    exact free y
  simpa only [W,card_map] using RootContraction.untouched_upper g works ordinary idle

/-- Every vertex in the orbit of a free vertex inherits the edge budget. -/
theorem upper_of_untouched_orbit (g : Coloring (n+1) n) {w : Lines (n+1)}
    (win : Works g w) (ordinary : Fin n) {r : Fin (n+1)}
    (free : ∀ v, ¬ Touch w v r) (move : SymmetrySends g r (Fin.last n)) :
    Upper (restrict g) w.card := by
  obtain ⟨p,q,atRoot,colors⟩ := move
  exact upper_from_free_relabel g g win ordinary free p q atRoot colors

/-- At orders for which the optimal budget forces a free vertex, a
vertex-transitive completion attains the conjectured bound exactly when
its prescribed deletion does. -/
theorem exact_deletion_iff (hn : 3≤n) (g : Coloring (n+1) n) (b : Nat)
    (budget : b = (2*n+2)/3) (gap : 3*b < 2*(n+1))
    (transitive : ∀ r, SymmetrySends g r (Fin.last n)) :
    Exact (restrict g) b ↔ Exact g b := by
  constructor
  · rintro ⟨⟨w,leg,sz,win⟩,_⟩
    apply exact_of_upper (upper_from_deletion g ⟨w,leg,sz.le,win⟩)
    simpa only [budget] using (fun w (h : Legal w) (hw : Works g w) => even_lower (by omega : 3≤n+1) g h hw)
  · rintro ⟨⟨w,leg,sz,win⟩,_⟩
    obtain ⟨r,hr,_⟩ := unique_untouched (by omega : 3≤n+1) g leg win (by omega)
    have upper := upper_of_untouched_orbit g win ⟨0,by omega⟩ hr (transitive r)
    rw [sz] at upper
    apply exact_of_upper upper
    simpa only [budget] using (fun w (h : Legal w) (hw : Works (restrict g) w) => odd_lower hn _ h hw)

theorem exact_fifteen_of_transitive_completion (g : Coloring 15 15)
    (transitive : ∀ r, SymmetrySends (augment (by decide : 15%2=1) g) r (Fin.last 15))
    (sixteen : Exact (augment (by decide : 15%2=1) g) 10) : Exact g 10 := by
  simpa only [restrict_augment] using
    (exact_deletion_iff (by decide) (augment (by decide) g) 10 rfl (by decide) transitive).mpr sixteen

#print axioms exact_deletion_iff
#print axioms exact_fifteen_of_transitive_completion
end WildExact
