import RootRoles

namespace WildSixShapes
open Finset WildExact

set_option maxRecDepth 3500
set_option maxHeartbeats 650000

inductive BaseShape where
  | rainbow
  | oneDouble
  | twoDoubles (k : Fin 4)
  deriving DecidableEq

def BaseShape.roots : BaseShape → Finset V
  | .rainbow => {0}
  | .oneDouble => {0,4}
  | .twoDoubles k => rootRoles k

def BaseShape.color : BaseShape → Edge → Fin 15
  | .twoDoubles k, e => canonical k e
  | shape, e =>
    let (x,y) := ends e
    if shape = .oneDouble ∧ e = {2,3} then 0
    else ⟨(x.val*(11-x.val)/2 + (y.val-x.val-1)) % 15,Nat.mod_lt _ (by decide)⟩

private def repeatEdges : Matching := {{0,1},{2,3}}
private def placements (v : V) :=
  (permsOfFinset (univ : Finset V)).image
    (fun p => (repeatEdges.image (fun e => e.map p.toEmbedding),p v))

private theorem rooted_doubles :
    matchings ×ˢ (univ : Finset V) = BaseShape.oneDouble.roots.biUnion placements := by native_decide

private theorem rich_names : (∀ e ∈ edges, ∀ d ∈ edges,
    BaseShape.rainbow.color e = BaseShape.rainbow.color d ↔ e = d) ∧
    (∀ e ∈ edges, ∀ d ∈ edges, e ≠ d →
    (BaseShape.oneDouble.color e = BaseShape.oneDouble.color d ↔ e ∈ repeatEdges ∧ d ∈ repeatEdges)) := by
  constructor <;> native_decide

private theorem in_edges (p : Equiv.Perm V) {e : Edge} (he : e ∈ edges) :
    e.map p.toEmbedding ∈ edges :=
  mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (mem_powersetCard.mp he).2⟩

private theorem equal_double (g : Coloring 6 15) (cap : ∀ c,(fiber g c).card ≤ 2)
    {e d : Edge} (he : e ∈ edges) (hd : d ∈ edges) (ne : e ≠ d) (eq : label g e = label g d) :
    (fiber g (label g e)).card = 2 := by
  have bigger : 1 < (fiber g (label g e)).card := one_lt_card.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩,d,mem_filter.mpr ⟨hd,eq.symm⟩,ne⟩
  have upper := cap (label g e)
  omega

/-- Every proper six-set using at least fourteen colors with multiplicities
at most two has one of three fully colored, rooted initializers. -/
private theorem rich_base (g : Coloring 6 15) (x : V) (cap : ∀ c,(fiber g c).card ≤ 2)
    (rich : 14 ≤ (univ.filter (fun c => 0 < (fiber g c).card)).card) :
    ∃ shape : BaseShape, ∃ v ∈ shape.roots, ∃ p : Equiv.Perm V, ∃ q : Equiv.Perm (Fin 15),
      p v = x ∧ ∀ e ∈ edges, q (shape.color e) = label g (e.map p.toEmbedding) := by
  classical
  let doubles : Finset (Fin 15) := univ.filter (fun c => (fiber g c).card = 2)
  have count := count_doubles g cap
  change _ + doubles.card = 15 at count
  by_cases none : doubles.card = 0
  · let p := Equiv.swap 0 x
    obtain ⟨q,hq⟩ := palette_permutation (fun e : ↥edges => BaseShape.rainbow.color e.val)
      (fun e : ↥edges => label g (e.val.map p.toEmbedding)) (by
        intro e d
        rw [rich_names.1 e.val e.property d.val d.property]
        constructor
        · intro eq; exact congrArg (fun j : ↥edges => label g (j.val.map p.toEmbedding)) (Subtype.ext eq)
        · intro eq
          by_contra ne
          have two := equal_double g cap (in_edges p e.property) (in_edges p d.property)
            ((Finset.map_injective p.toEmbedding).ne ne) eq
          have mem : label g (e.val.map p.toEmbedding) ∈ doubles := mem_filter.mpr ⟨mem_univ _,two⟩
          exact not_mem_empty _ ((card_eq_zero.mp none) ▸ mem))
    exact ⟨.rainbow,0,mem_singleton_self _,p,q,Equiv.swap_apply_left _ _,fun e he => hq ⟨e,he⟩⟩
  · obtain ⟨c,only⟩ := card_eq_one.mp (by omega : doubles.card = 1)
    have two : (fiber g c).card = 2 := (mem_filter.mp (show c ∈ doubles from only.symm ▸ mem_singleton_self _)).2
    have cover : (fiber g c,x) ∈ matchings ×ˢ (univ : Finset V) :=
      mem_product.mpr ⟨double_fiber_mem g two,mem_univ _⟩
    rw [rooted_doubles] at cover
    obtain ⟨v,hv,hp⟩ := mem_biUnion.mp cover
    obtain ⟨p,_,hp⟩ := mem_image.mp hp
    obtain ⟨hf,hx⟩ := Prod.mk.inj hp
    have repeated (e : Edge) : e ∈ repeatEdges ↔ e.map p.toEmbedding ∈ fiber g c := by
      rw [← hf]
      constructor
      · exact mem_image_of_mem _
      · intro he
        obtain ⟨d,hd,eq⟩ := mem_image.mp he
        exact (Finset.map_injective p.toEmbedding eq) ▸ hd
    obtain ⟨q,hq⟩ := palette_permutation (fun e : ↥edges => BaseShape.oneDouble.color e.val)
      (fun e : ↥edges => label g (e.val.map p.toEmbedding)) (by
        intro e d
        by_cases eq : e.val = d.val
        · simp [eq]
        rw [rich_names.2 e.val e.property d.val d.property eq,repeated,repeated]
        constructor
        · rintro ⟨he,hd⟩
          exact (mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm
        · intro h
          have two := equal_double g cap (in_edges p e.property) (in_edges p d.property)
            ((Finset.map_injective p.toEmbedding).ne eq) h
          have mem : label g (e.val.map p.toEmbedding) ∈ doubles := mem_filter.mpr ⟨mem_univ _,two⟩
          rw [only,mem_singleton] at mem
          exact ⟨mem_filter.mpr ⟨in_edges p e.property,mem⟩,mem_filter.mpr ⟨in_edges p d.property,h.symm.trans mem⟩⟩)
    exact ⟨.oneDouble,v,hv,p,q,hx,fun e he => hq ⟨e,he⟩⟩

/-- The prescribed vertex belongs to the initial six and stays in its named
position under the same permutations that normalize every base edge. -/
theorem all_rooted_initializers (g : Coloring 16 15) (r : Fin 16) :
    ∃ s : V ↪o Fin 16, ∃ shape : BaseShape, ∃ v ∈ shape.roots,
      ∃ p : Equiv.Perm V, ∃ q : Equiv.Perm (Fin 15), s (p v) = r ∧
      ∀ e ∈ edges, q (shape.color e) = label (restriction g s) (e.map p.toEmbedding) := by
  obtain ⟨s,hr,small,many|⟨k,v,hv,p,q,hroot,colors⟩⟩ := canonical_rooted_start g r
  · obtain ⟨x,_,hx⟩ := mem_image.mp hr
    obtain ⟨shape,v,hv,p,q,hp,colors⟩ := rich_base _ x small many
    exact ⟨s,shape,v,hv,p,q,(congrArg s hp).trans hx,colors⟩
  · exact ⟨s,.twoDoubles k,v,hv,p,q,hroot,colors⟩

#print axioms all_rooted_initializers
end WildSixShapes
