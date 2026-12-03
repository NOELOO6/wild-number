import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset

namespace WildSixShapes
open Finset
abbrev V := Fin 6
abbrev Edge := Finset V
abbrev Matching := Finset Edge
abbrev Shape := Finset Matching

def edges : Finset Edge := (univ : Finset V).powersetCard 2
def separate (M : Matching) : Bool :=
  decide (∀ e ∈ M, ∀ d ∈ M, e = d ∨ Disjoint e d)
def matchings : Finset Matching := (edges.powersetCard 2).filter (fun M => separate M)
def shapes : Finset Shape := (matchings.powersetCard 2).filter fun P =>
  ∀ M ∈ P, ∀ N ∈ P, M = N ∨ Disjoint M N

def reps (k : Fin 4) : Shape :=
  let red : Matching := {{0,1},{2,3}}
  let blue : Matching := match k.val with
    | 0 => {{0,2},{1,3}}
    | 1 => {{0,2},{1,4}}
    | 2 => {{0,2},{4,5}}
    | _ => {{0,4},{2,5}}
  {red,blue}

def rename (p : Equiv.Perm V) (P : Shape) : Shape :=
  P.image (fun M => M.image (fun e => e.map p.toEmbedding))

def orbit (k : Fin 4) : Finset Shape :=
  (permsOfFinset (univ : Finset V)).image (fun p => rename p (reps k))

theorem all_shapes : shapes = univ.biUnion orbit := by native_decide
theorem orbit_counts :
    shapes.card = 765 ∧ (orbit 0).card = 45 ∧ (orbit 1).card = 360 ∧
      (orbit 2).card = 180 ∧ (orbit 3).card = 180 := by native_decide

/-- Every placement of the four repeated edges agrees, up to a genuine
permutation of the six vertices and the unordered choice of the two colors,
with one of the four bases used by the extension search. -/
theorem normalize (R B : Matching) (hr : R.card=2) (hb : B.card=2)
    (re : ∀ e∈R, e.card=2) (be : ∀ e∈B, e.card=2)
    (rs : ∀ e∈R, ∀ d∈R, e=d ∨ Disjoint e d) (bs : ∀ e∈B, ∀ d∈B, e=d ∨ Disjoint e d)
    (different : R ≠ B) (dis : Disjoint R B) :
    ∃ k : Fin 4, ∃ p : Equiv.Perm V, rename p (reps k) = {R,B} := by
  have inlet (M : Matching) (size : M.card=2) (eSize : ∀ e∈M, e.card=2)
      (d : ∀ e∈M, ∀ b∈M, e=b ∨ Disjoint e b) : M ∈ matchings := by
    apply mem_filter.mpr
    constructor
    · exact mem_powersetCard.mpr ⟨fun e he => mem_powersetCard.mpr ⟨subset_univ _,eSize _ he⟩,size⟩
    · simpa [separate] using d
  have h : ({R,B} : Shape) ∈ shapes := by
    have rM := inlet R hr re rs
    have bM := inlet B hb be bs
    apply mem_filter.mpr
    constructor
    · exact mem_powersetCard.mpr ⟨by
        intro M hM
        rcases mem_insert.mp hM with h|h
        · exact h ▸ rM
        · exact (mem_singleton.mp h) ▸ bM, card_pair different⟩
    · simp [dis,dis.symm]
  rw [all_shapes] at h
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
  obtain ⟨p,_,hp⟩ := mem_image.mp hk
  exact ⟨k,p,hp⟩

#print axioms normalize
end WildSixShapes
