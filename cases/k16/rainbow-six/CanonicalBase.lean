import ShapeReduction
import Mathlib.Logic.Equiv.Fintype

namespace WildSixShapes
open Finset WildExact

/-- Equal color classes on the used edges give a permutation of the
entire finite palette, including the colors absent from the base. -/
theorem palette_permutation {E C : Type} [Finite C] (f g : E → C)
    (same : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ p : Equiv.Perm C, ∀ x,p (f x) = g x := by
  classical
  let fwd (a : Set.range f) : Set.range g := ⟨g a.property.choose,Set.mem_range_self _⟩
  let rev (b : Set.range g) : Set.range f := ⟨f b.property.choose,Set.mem_range_self _⟩
  have fw (a : Set.range f) (x : E) (h : f x=a.val) : (fwd a).val=g x :=
    (same _ _).mp (a.property.choose_spec.trans h.symm)
  have rv (b : Set.range g) (x : E) (h : g x=b.val) : (rev b).val=f x :=
    (same _ _).mpr (b.property.choose_spec.trans h.symm)
  let e : Set.range f ≃ Set.range g := {
    toFun := fwd, invFun := rev
    left_inv := fun a => Subtype.ext ((rv (fwd a) _ rfl).trans a.property.choose_spec)
    right_inv := fun b => Subtype.ext ((fw (rev b) _ rfl).trans b.property.choose_spec) }
  refine ⟨e.extendSubtype,fun x => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ (Set.mem_range_self x)]
  exact fw _ x rfl

/-- Colors are originally numbered by the edge's position in lexicographic
order. The two distinguished edges receive the earlier color of their pair. -/
def canonical (k : Fin 4) (e : Edge) : Fin 15 :=
  let a := (ends e).1.val
  let b := (ends e).2.val
  let extra : Edge := match k.val with
    | 0 => {1,3} | 1 => {1,4} | 2 => {4,5} | _ => {2,5}
  if e = {2,3} then 0 else if e=extra then (if k=3 then 3 else 1)
  else ⟨(a*(11-a)/2 + (b-a-1)) % 15,Nat.mod_lt _ (by decide)⟩

def together (P : Shape) (e d : Edge) := ∃ M ∈ P, e ∈ M ∧ d ∈ M
instance (P : Shape) (e d : Edge) : Decidable (together P e d) :=
  inferInstanceAs (Decidable (∃ M ∈ P, e ∈ M ∧ d ∈ M))

private theorem table : ∀ k : Fin 4, ∀ e ∈ edges, ∀ d ∈ edges, e ≠ d →
    (canonical k e = canonical k d ↔ together (reps k) e d) := by native_decide

private theorem transported (p : Equiv.Perm V) (P : Shape) (e d : Edge) :
    together (rename p P) (e.map p.toEmbedding) (d.map p.toEmbedding) ↔ together P e d := by
  constructor
  · rintro ⟨N,hN,he,hd⟩
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
    obtain ⟨a,ha,ea⟩ := mem_image.mp he
    obtain ⟨b,hb,db⟩ := mem_image.mp hd
    exact ⟨M,hM,Finset.map_injective p.toEmbedding ea ▸ ha,
      Finset.map_injective p.toEmbedding db ▸ hb⟩
  · rintro ⟨M,hM,he,hd⟩
    exact ⟨_,mem_image_of_mem _ hM,mem_image_of_mem _ he,mem_image_of_mem _ hd⟩

private theorem mapped_edge (p : Equiv.Perm V) {e : Edge} (he : e ∈ edges) :
    e.map p.toEmbedding ∈ edges :=
  mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (mem_powersetCard.mp he).2⟩

/-- After relabeling vertices and all fifteen colors, every edge in the
thirteen-color base has exactly its initializer color. -/
theorem exact_base (g : Coloring 6 15) (cap : ∀ c,(fiber g c).card≤2)
    (palette : (univ.filter (fun c => 0 < (fiber g c).card)).card=13) :
    ∃ k : Fin 4, ∃ p : Equiv.Perm V, ∃ colors : Equiv.Perm (Fin 15),
      ∀ e ∈ edges, colors (canonical k e) = label g (e.map p.toEmbedding) := by
  obtain ⟨a,b,_,ab,k,p,hp⟩ := thirteen g cap palette
  have link (e d : Edge) (he : e ∈ edges) (hd : d ∈ edges) (ne : e ≠ d) :
      label g e = label g d ↔ together ({fiber g a, fiber g b} : Shape) e d := by
    constructor
    · intro same
      let c := label g e
      have ec : e ∈ fiber g c := mem_filter.mpr ⟨he,rfl⟩
      have dc : d ∈ fiber g c := mem_filter.mpr ⟨hd,same.symm⟩
      have two := (one_lt_card.mpr ⟨e,ec,d,dc,ne⟩)
      have eq : (fiber g c).card=2 := by have := cap c; omega
      have h : c ∈ univ.filter (fun j => (fiber g j).card=2) := mem_filter.mpr ⟨mem_univ _,eq⟩
      rw [ab] at h
      rcases mem_insert.mp h with ca|cb
      · exact ⟨_,mem_insert_self _ _,ca ▸ ec,ca ▸ dc⟩
      · have cb' := mem_singleton.mp cb
        exact ⟨_,mem_insert_of_mem (mem_singleton_self _),cb' ▸ ec,cb' ▸ dc⟩
    · rintro ⟨M,hM,em,dm⟩
      rcases mem_insert.mp hM with rfl|h
      · exact (mem_filter.mp em).2.trans (mem_filter.mp dm).2.symm
      · obtain rfl := mem_singleton.mp h
        exact (mem_filter.mp em).2.trans (mem_filter.mp dm).2.symm
  obtain ⟨colors,action⟩ := palette_permutation (fun e : ↥edges => canonical k e.val)
    (fun e : ↥edges => label g (e.val.map p.toEmbedding)) (by
      intro e d
      by_cases same : e=d
      · simp [same]
      have ne : e.val ≠ d.val := fun eq => same (Subtype.ext eq)
      rw [table k _ e.property _ d.property ne, ← transported p (reps k), hp]
      exact (link _ _ (mapped_edge p e.property) (mapped_edge p d.property)
        ((Finset.map_injective p.toEmbedding).ne ne)).symm)
  exact ⟨k,p,colors,fun e he => action ⟨e,he⟩⟩

/-- A complete initializer for an arbitrary minimum proper K16 coloring.
Both permutations are actual bijections, so the same color names apply
when the coloring is extended to the remaining vertices. -/
theorem canonical_start (g : Coloring 16 15) (r : Fin 16) :
    ∃ s : V ↪o Fin 16, r ∈ univ.image s ∧ (∀ c,(fiber (restriction g s) c).card ≤ 2) ∧
      (14 ≤ (univ.filter (fun c => 0 < (fiber (restriction g s) c).card)).card ∨
        ∃ k : Fin 4, ∃ p : Equiv.Perm V, ∃ colors : Equiv.Perm (Fin 15), ∀ e ∈ edges,
          colors (canonical k e) = label (restriction g s) (e.map p.toEmbedding)) := by
  obtain ⟨s,hr,small,used⟩ := rooted_six_coordinates g r
  refine ⟨s,hr,small,?_⟩
  by_cases many : 14 ≤ (univ.filter (fun c => 0 < (fiber (restriction g s) c).card)).card
  · exact .inl many
  · exact .inr (exact_base _ small (by omega))

#print axioms canonical_start
#print axioms exact_base
end WildSixShapes
