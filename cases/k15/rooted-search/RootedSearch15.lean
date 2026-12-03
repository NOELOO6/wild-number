import RootInitializers
import NormalizedSearch
import OrbitDeletion

namespace WildSixShapes
open Finset WildExact

/-- The finite extension tasks prescribe every base edge and prohibit
wild edges touching the selected base vertex. -/
def RootTask (shape : BaseShape) (v : V) : Prop :=
  ∀ g : Coloring 16 15,
    (∀ i j : V, i ≠ j → g.paint (firstSix i) (firstSix j) = shape.color {i,j}) →
    ∃ w : Lines 16, Legal w ∧ w.card ≤ 10 ∧ Works g w ∧ ∀ x, ¬Touch w x (firstSix v)

theorem task_count :
    BaseShape.rainbow.roots.card + BaseShape.oneDouble.roots.card +
    (∑ k : Fin 4, (BaseShape.twoDoubles k).roots.card) = 14 := by decide

/-- An exhaustive check of these fourteen rooted initializers suffices to
prove the sharp bound for every proper fifteen-color K15 coloring. -/
theorem exact_fifteen_from_root_tasks
    (solved : ∀ shape : BaseShape, ∀ v ∈ shape.roots, RootTask shape v)
    (g : Coloring 15 15) : Exact g 10 := by
  let G := augment (by decide : 15%2=1) g
  obtain ⟨s,shape,v,hv,p,q,hr,colors⟩ := all_rooted_initializers G (Fin.last 15)
  obtain ⟨move,acts⟩ := palette_permutation (fun i : V => firstSix i) (fun i => s (p i)) (by
    intro a b
    simp only [EmbeddingLike.apply_eq_iff_eq,Equiv.apply_eq_iff_eq])
  let h := newNames G move q
  have painted (i j : V) (ne : i ≠ j) :
      h.paint (firstSix i) (firstSix j) = shape.color {i,j} := by
    have edge : ({i,j} : Edge) ∈ edges := mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩
    have col := colors {i,j} edge
    rw [Finset.map_insert,Finset.map_singleton,label_pair] at col
    change q.symm (G.paint (move (firstSix i)) (move (firstSix j))) = shape.color {i,j}
    rw [acts,acts]
    apply q.injective
    exact (q.apply_symm_apply _).trans col.symm
  obtain ⟨w,_,sz,works,free⟩ := solved shape v hv h painted
  have upper := upper_from_free_relabel G h works 0 free move q ((acts v).trans hr)
    (fun a b _ => (q.apply_symm_apply (G.paint (move a) (move b))).symm)
  obtain ⟨W,legal,bound,win⟩ := upper
  apply exact_of_upper _ (fun _ => odd_lower (by decide) g)
  refine ⟨W,legal,bound.trans sz,?_⟩
  simpa only [G,restrict_augment] using win

#print axioms exact_fifteen_from_root_tasks
end WildSixShapes
