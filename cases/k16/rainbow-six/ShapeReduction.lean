import ColorShapes
import HighColorSix
import Mathlib.Data.Finset.Sort

namespace WildSixShapes
open Finset WildExact WildSieve

set_option maxHeartbeats 600000

private theorem in_lower {A : Type} [LinearOrder A] (f : A → A) (S : Finset A) (x : A) :
    x ∈ lowerEnds f S ↔ x ∈ S ∧ x < f x ∧ f x ∈ S := mem_filter

def restriction (g : Coloring 16 15) (s : V ↪o Fin 16) : Coloring 6 15 where
  paint x y := g.paint (s x) (s y)
  symm x y := g.symm (s x) (s y)
  proper x y z xy xz eq := s.injective (g.proper (s x) (s y) (s z) (s.injective.ne xy) (s.injective.ne xz) eq)

private theorem end_spec : ∀ e : Edge, e.card=2 →
    (ends e).1 < (ends e).2 ∧ e = {(ends e).1,(ends e).2} := by decide
private theorem increasing : ∀ x y : V, x < y → ends {x,y}=(x,y) := by decide

/-- The color multiplicities on the six labels count the same matching
edges as the graph-level count on their image. -/
theorem fiber_count (g : Coloring 16 15) (s : V ↪o Fin 16) (c : Fin 15) :
    (fiber (restriction g s) c).card = Inside (coloringFactor g) c (univ.image s) := by
  classical
  have endpoint (e : Edge) (h : e ∈ fiber (restriction g s) c) :
      mate g c (s (ends e).1) = s (ends e).2 := by
    have lt := (end_spec e (mem_powersetCard.mp (mem_filter.mp h).1).2).1
    exact g.proper _ _ _ (mate_spec g c _).1 (s.strictMono lt).ne
      ((mate_spec g c _).2.trans (mem_filter.mp h).2.symm)
  apply card_bij (fun e _ => s (ends e).1)
  · intro e h
    have lt := (end_spec e (mem_powersetCard.mp (mem_filter.mp h).1).2).1
    apply (in_lower _ _ _).mpr
    change _ ∧ s (ends e).1 < mate g c (s (ends e).1) ∧ mate g c (s (ends e).1) ∈ _
    rw [endpoint e h]
    exact ⟨mem_image_of_mem _ (mem_univ _), s.strictMono lt, mem_image_of_mem _ (mem_univ _)⟩
  · intro a ha b hb h
    have l := s.injective h
    have r := s.injective ((endpoint a ha).symm.trans ((congrArg (mate g c) h).trans (endpoint b hb)))
    calc
      a = {(ends a).1,(ends a).2} := (end_spec a (mem_powersetCard.mp (mem_filter.mp ha).1).2).2
      _ = {(ends b).1,(ends b).2} := by rw [l,r]
      _ = b := (end_spec b (mem_powersetCard.mp (mem_filter.mp hb).1).2).2.symm
  · intro u hu
    obtain ⟨inside,lt,partner⟩ := (in_lower _ _ _).mp hu
    obtain ⟨x,_,hx⟩ := mem_image.mp inside
    obtain ⟨y,_,hy⟩ := mem_image.mp partner
    change s y = mate g c u at hy
    have xy : x < y := s.lt_iff_lt.mp (by rw [hx,hy]; exact lt)
    have ends' := increasing x y xy
    refine ⟨{x,y},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair xy.ne⟩,?_⟩,?_⟩
    · change g.paint (s (ends {x,y}).1) (s (ends {x,y}).2) = c
      simpa only [ends',hx,hy] using (mate_spec g c u).2
    · simpa only [ends'] using hx

/-- A six-point restriction through the named point, with matching
multiplicities counted in the coordinate system of the finite search. -/
theorem rooted_six_coordinates (g : Coloring 16 15) (r : Fin 16) :
    ∃ s : V ↪o Fin 16, r ∈ univ.image s ∧ (∀ c,(fiber (restriction g s) c).card ≤ 2) ∧
      13 ≤ (univ.filter (fun c => 0 < (fiber (restriction g s) c).card)).card := by
  obtain ⟨B,hr,size,cap,used⟩ := WildRootedFive.six_through g r
  let s := B.orderEmbOfFin size
  have imageB : univ.image s = B := by
    ext v
    simp only [mem_image,mem_univ,true_and]
    change v ∈ Set.range (B.orderEmbOfFin size) ↔ v ∈ B
    rw [range_orderEmbOfFin]
    rfl
  have count (c : Fin 15) : (fiber (restriction g s) c).card = Inside (coloringFactor g) c B := by
    rw [fiber_count,imageB]
  have small (c) := (count c).le.trans (cap c)
  refine ⟨s,imageB.symm ▸ hr,small,?_⟩
  simpa only [count] using used

/-- The four bases for the exhaustive search occur directly in the graph
problem. A base with at least fourteen distinct colors is the other case. -/
theorem rooted_shape_reduction (g : Coloring 16 15) (r : Fin 16) :
    ∃ s : V ↪o Fin 16, r ∈ univ.image s ∧
      (∀ c,(fiber (restriction g s) c).card ≤ 2) ∧
      (14 ≤ (univ.filter (fun c => 0 < (fiber (restriction g s) c).card)).card ∨
        ∃ a b : Fin 15, a ≠ b ∧ univ.filter (fun c => (fiber (restriction g s) c).card=2) = {a,b} ∧
          ∃ k : Fin 4, ∃ p : Equiv.Perm V, rename p (reps k) = {fiber (restriction g s) a,
            fiber (restriction g s) b}) := by
  obtain ⟨s,hr,small,used⟩ := rooted_six_coordinates g r
  refine ⟨s,hr,small,?_⟩
  by_cases enough : 14 ≤ (univ.filter (fun c => 0 < (fiber (restriction g s) c).card)).card
  · exact .inl enough
  · apply Or.inr
    apply thirteen _ small
    omega

#print axioms rooted_shape_reduction
end WildSixShapes
