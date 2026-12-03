import CanonicalBase

namespace WildSixShapes
open Finset WildExact

/-- One representative for each vertex orbit of each of the four six-point
bases. The root remains distinguished through the extension search. -/
def rootRoles (k : Fin 4) : Finset V :=
  match k.val with
  | 0 => {0,4}
  | 1 => {0,1,3,5}
  | 2 => {0,1,4}
  | _ => {0,1}

private def automorphisms (k : Fin 4) :=
  (permsOfFinset (univ : Finset V)).filter fun p => rename p (reps k) = reps k

private def vertexOrbit (k : Fin 4) (v : V) := (automorphisms k).image (fun p => p v)

private theorem roleTable : ∀ k : Fin 4,
    (rootRoles k).biUnion (vertexOrbit k) = univ ∧
    ∀ i ∈ rootRoles k, ∀ j ∈ rootRoles k, i ≠ j →
      Disjoint (vertexOrbit k i) (vertexOrbit k j) := by native_decide

private theorem preservesPalette : ∀ k : Fin 4, ∀ p ∈ automorphisms k,
    ∀ e ∈ edges, ∀ d ∈ edges, canonical k e = canonical k d ↔
    canonical k (e.map p.toEmbedding) = canonical k (d.map p.toEmbedding) := by native_decide

/-- The actual graph, its colors, and its prescribed root all use the
same coordinate system. The root occupies one of eleven listed positions
when the initial six-set has thirteen colors. -/
theorem canonical_rooted_start (g : Coloring 16 15) (r : Fin 16) :
    ∃ s : V ↪o Fin 16, r ∈ univ.image s ∧ (∀ c,(fiber (restriction g s) c).card ≤ 2) ∧
      (14 ≤ (univ.filter (fun c => 0 < (fiber (restriction g s) c).card)).card ∨
        ∃ k : Fin 4, ∃ v ∈ rootRoles k, ∃ p : Equiv.Perm V, ∃ q : Equiv.Perm (Fin 15),
        s (p v) = r ∧ ∀ e ∈ edges, q (canonical k e) = label (restriction g s) (e.map p.toEmbedding)) := by
  obtain ⟨s,hr,small,many|⟨k,p,q,hp⟩⟩ := canonical_start g r
  · exact ⟨s,hr,small,.inl many⟩
  refine ⟨s,hr,small,.inr ?_⟩
  obtain ⟨x,_,hx⟩ := mem_image.mp hr
  have covered : p.symm x ∈ (rootRoles k).biUnion (vertexOrbit k) := by rw [(roleTable k).1]; simp
  obtain ⟨v,hv,h⟩ := mem_biUnion.mp covered
  obtain ⟨a,ha,atRoot⟩ := mem_image.mp h
  obtain ⟨b,colors⟩ := palette_permutation (fun e : ↥edges => canonical k e.val)
    (fun e : ↥edges => canonical k (e.val.map a.toEmbedding)) (fun e d =>
      preservesPalette k a ha _ e.property _ d.property)
  refine ⟨k,v,hv,a.trans p,b.trans q,?_,?_⟩
  · simpa only [Equiv.trans_apply,atRoot,Equiv.apply_symm_apply] using hx
  · intro e he
    have mapped : e.map a.toEmbedding ∈ edges :=
      mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (mem_powersetCard.mp he).2⟩
    change q (b (canonical k e)) = _
    rw [colors ⟨e,he⟩]
    exact (hp _ mapped).trans (by rw [map_map]; rfl)

#print axioms canonical_rooted_start
end WildSixShapes
