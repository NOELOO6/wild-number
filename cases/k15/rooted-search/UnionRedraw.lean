import PartialLayouts15

namespace WildUnionRedraw
open Finset WildExact WildSieve WildSixBlocks WildPartialCuts

local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq

variable {A C : Type} [LinearOrder A]

/-- Keeping all other matchings fixes the edge set available to the moving colors. -/
theorem confined (F G : Factor A C) (M : Finset C)
    (keep : ∀ d ∉ M, G.f d = F.f d) {c : C} (hc : c ∈ M) (x : A) :
    G.f c x ∈ M.image (fun d => F.f d x) := by
  obtain ⟨d,hd⟩ := F.edge x (G.f c x) (G.moving c x)
  refine mem_image.mpr ⟨d,?_,hd⟩
  by_contra h
  have eq : G.f d x = G.f c x := (congrFun (keep d h) x).trans hd
  exact h ((G.unique x eq).symm ▸ hc)

theorem open_in_union [Fintype A] (F G : Factor A C) (M : Finset C)
    (keep : ∀ d ∉ M, G.f d = F.f d) {c : C} (hc : c ∈ M) (S : Finset A) (fuel : Nat)
    (test : let D := fun x => M.image (fun d => F.f d x)
      (canPair D fuel S && canPair D fuel Sᶜ) = false) : ¬Closed (G.f c) S := by
  intro closed
  have complement : Closed (G.f c) Sᶜ := fun x hx => mem_compl.mpr (fun h =>
    mem_compl.mp hx ((G.invol c x) ▸ closed (G.f c x) h))
  have pass := canPair_of_closed (G.f c) (G.invol c) (G.moving c)
    (fun x => M.image (fun d => F.f d x)) (confined F G M keep hc) fuel
  dsimp only at test
  rw [pass S closed, pass Sᶜ complement] at test
  contradiction

/-- The old fixed colors must cross each cut. For the other colors it is enough
that the common pool of available edges cannot pair off one side. -/
def CutSafe (F : Factor V (Fin 15)) (M : Finset (Fin 15)) (S : Finset V) : Prop :=
  (∀ c ∉ M, ¬Closed (F.f c) S) ∧
  ((canPair (fun x => M.image (fun d => F.f d x)) 8 S &&
    canPair (fun x => M.image (fun d => F.f d x)) 8 Sᶜ) = false)

theorem exact_of_redraw (g : Coloring 15 15) (F : Factor V (Fin 15)) (M : Finset (Fin 15))
    (keep : ∀ d ∉ M, mate (augment (by decide) g) d = F.f d)
    (T : Fin 5 → Finset V) (size : ∀ i, (T i).card = 3)
    (apart : Pairwise fun i j => Disjoint (T i) (T j))
    (cover : univ.biUnion T = univ.erase (Fin.last 15))
    (single : ∀ i, CutSafe F M (insert (Fin.last 15) (T i)))
    (pair : ∀ i j, i ≠ j → CutSafe F M (T i ∪ T j)) : Exact g 10 := by
  have works (c : Fin 15) (S : Finset V) (h : CutSafe F M S) :
      ¬Closed (mate (augment (by decide) g) c) S := by
    by_cases hc : c ∈ M
    · exact open_in_union F (coloringFactor (augment (by decide) g)) M keep hc S 8 h.2
    · rw [keep c hc]
      exact h.1 c hc
  exact exact_fifteen g T size apart cover (fun c i => works c _ (single i))
    (fun c i j h => works c _ (pair i j h))

#print axioms exact_of_redraw
end WildUnionRedraw
