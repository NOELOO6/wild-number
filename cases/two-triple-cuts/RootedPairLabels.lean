import SquareColorings

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace WildNumber.SquareColorings
open Finset WildExact WildNumber.ManySquares
noncomputable section

/-- The matching color on the edge xy fixes both endpoints. -/
private theorem edge_at_pair (g : G) {x y : V} (ne : x ≠ y) :
    edge g (g.paint x y) x = {x,y} := by
  have h := mate_spec g (g.paint x y) x
  have eq := g.proper _ _ _ h.1 ne h.2
  simp [edge,eq]

private theorem paint_of_same (g : G) (c : C) {x y : V} (ne : x ≠ y)
    (eq : edge g c x = edge g c y) : g.paint x y = c := by
  have mem : y ∈ edge g c x := eq ▸ in_edge g c y
  rcases mem_insert.mp mem with e|e
  · exact (ne e.symm).elim
  · rw [mem_singleton.mp e]
    exact (mate_spec g c x).2

private theorem two_edges (g : G) (c : C) {s : Finset V} (hs : s ∈ colorFours g c) :
    ∃ e ∈ edges g c, ∃ f ∈ edges g c, s=e∪f := by
  obtain ⟨v,_,h⟩ := mem_biUnion.mp hs
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  exact ⟨_,edges_mem g c v,_,(mem_erase.mp hf).2,rfl⟩

private theorem triangle_color (g : G) (c : C) {x y z : V} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    {s : Finset V} (hs : s ∈ colorFours g c) (hx : x∈s) (hy : y∈s) (hz : z∈s) :
    g.paint x y=c ∨ g.paint x z=c ∨ g.paint y z=c := by
  obtain ⟨e,he,f,hf,rfl⟩ := two_edges g c hs
  have split (v : V) (hv : v ∈ e∪f) : edge g c v = e ∨ edge g c v = f :=
    (mem_union.mp hv).imp (owner g c he) (owner g c hf)
  have a := split x hx
  have b := split y hy
  have d := split z hz
  have left := paint_of_same g c xy
  have mid := paint_of_same g c xz
  have right := paint_of_same g c yz
  rcases a with a|a <;> rcases b with b|b <;> rcases d with d|d <;> solve
    | exact Or.inl (left (a.trans b.symm))
    | exact Or.inr (Or.inl (mid (a.trans d.symm)))
    | exact Or.inr (Or.inr (right (b.trans d.symm)))

def throughThree (g : G) (c : C) (x y z : V) : Sets :=
  (colorFours g c).filter (fun s => x∈s ∧ y∈s ∧ z∈s)

private theorem one_completion (g : G) {x y z : V} (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (throughThree g (g.paint x y) x y z).card=1 := by
  let c := g.paint x y
  have e : edge g c x = {x,y} := edge_at_pair g xy
  have ze : z ∉ edge g c x := by simp [e,xz.symm,yz.symm]
  have diff : edge g c z ≠ edge g c x := fun h => ze (h ▸ in_edge g c z)
  have allowed := mem_erase.mpr ⟨diff,edges_mem g c z⟩
  apply card_eq_one.mpr
  refine ⟨edge g c x ∪ edge g c z, ?_⟩
  ext s
  constructor
  · intro h
    obtain ⟨hs,hx,_,hz⟩ := mem_filter.mp h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ((through_iff g c x).mpr ⟨hs,hx⟩)
    have own := owner g c (mem_erase.mp hf).2 ((mem_union.mp hz).resolve_left ze)
    simp [own]
  · intro h
    obtain rfl := mem_singleton.mp h
    have markedHere : edge g c x ∪ edge g c z ∈ marked g c x :=
      mem_image.mpr ⟨_,allowed,rfl⟩
    exact mem_filter.mpr ⟨((through_iff g c x).mp markedHere).1,mem_union_left _ (in_edge g c x),
      mem_union_left _ (by simp [e]),mem_union_right _ (in_edge g c z)⟩

/-- For a fixed color, three distinct points have exactly one completion
to a labeled four-set if the color occurs on their triangle. -/
theorem triangle_completions (g : G) (c : C) {x y z : V}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (throughThree g c x y z).card =
      if c ∈ ({g.paint x y,g.paint x z,g.paint y z} : Finset C) then 1 else 0 := by
  classical
  split_ifs with hc
  · simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl
    · exact one_completion g xy xz yz
    · have perm : throughThree g (g.paint x z) x y z = throughThree g (g.paint x z) x z y := by
        unfold throughThree
        apply filter_congr
        intro s _
        exact and_congr_right' and_comm
      rw [perm]
      exact one_completion g xz xy yz.symm
    · have perm : throughThree g (g.paint y z) x y z = throughThree g (g.paint y z) y z x := by
        unfold throughThree
        apply filter_congr
        intro s _
        exact ⟨fun a => ⟨a.2.1,a.2.2,a.1⟩,fun a => ⟨a.2.2,a.1,a.2.1⟩⟩
      rw [perm]
      exact one_completion g yz xy.symm xz.symm
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    intro s hs
    obtain ⟨hs,hx,hy,hz⟩ := mem_filter.mp hs
    have t := triangle_color g c xy xz yz hs hx hy hz
    simp only [mem_insert,mem_singleton] at hc
    exact hc (t.imp Eq.symm (Or.imp Eq.symm Eq.symm))

/-- The distinct rooted triples through an ordinary pair carry three
color labels in total, including multiplicities. -/
theorem three_labels_through_triangle (g : G) {x y z : V} (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (∑ c : C, (throughThree g c x y z).card) = 3 := by
  classical
  have a : g.paint x y ≠ g.paint x z := fun h => yz (g.proper _ _ _ xy xz h)
  have b : g.paint x y ≠ g.paint y z := fun h =>
    xz (g.proper _ _ _ xy.symm yz ((g.symm y x).trans h))
  have d : g.paint x z ≠ g.paint y z := fun h =>
    xy (g.proper _ _ _ xz.symm yz.symm ((g.symm z x).trans (h.trans (g.symm y z))))
  simp_rw [triangle_completions g _ xy xz yz]
  rw [Finset.sum_ite_mem]
  simp [a,b,d]

#print axioms three_labels_through_triangle
end
end WildNumber.SquareColorings
