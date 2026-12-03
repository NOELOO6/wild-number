import SixShapes
import ExactModel
import Factors

namespace WildSixShapes
open Finset WildExact WildSieve

def ends (e : Edge) : V × V := if h : e.Nonempty then (e.min' h,e.max' h) else (0,0)
def label (g : Coloring 6 15) (e : Edge) := g.paint (ends e).1 (ends e).2
def fiber (g : Coloring 6 15) (c : Fin 15) : Matching := edges.filter (fun e => label g e = c)

theorem label_pair (g : Coloring 6 15) (x y : V) :
    label g {x,y} = g.paint x y := by
  have z := (by decide : ∀ a b : V, ends {a,b} = (a,b) ∨ ends {a,b} = (b,a)) x y
  rcases z with h|h
  · simp [label,h]
  · simpa [label,h] using g.symm y x

private theorem pair_at (e : Edge) (sz : e.card=2) (x : V) (hx : x ∈ e) :
    ∃ y : V, x ≠ y ∧ e = {x,y} :=
  (by decide : ∀ E : Edge, E.card=2 → ∀ v ∈ E, ∃ u : V, v ≠ u ∧ E={v,u}) e sz x hx

private theorem two_ends {g : Coloring 6 15} {c : Fin 15} {e : Edge} (h : e ∈ fiber g c) :
    e.card=2 := (mem_powersetCard.mp (mem_filter.mp h).1).2

private theorem matching (g : Coloring 6 15) (c : Fin 15) :
    ∀ e∈fiber g c, ∀ d∈fiber g c, e=d ∨ Disjoint e d := by
  intro e he d hd
  by_cases dis : Disjoint e d
  · exact .inr dis
  obtain ⟨x,xe,xd⟩ := not_disjoint_iff.mp dis
  obtain ⟨y,xy,rfl⟩ := pair_at e (two_ends he) x xe
  obtain ⟨z,xz,rfl⟩ := pair_at d (two_ends hd) x xd
  have hy := (mem_filter.mp he).2
  have hz := (mem_filter.mp hd).2
  rw [label_pair] at hy hz
  exact .inl (congrArg (fun u : V => ({x,u} : Edge)) (g.proper x y z xy xz (hy.trans hz.symm)))

theorem double_fiber_mem (g : Coloring 6 15) {c : Fin 15} (two : (fiber g c).card = 2) :
    fiber g c ∈ matchings := by
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _,two⟩, by
    simpa only [separate,decide_eq_true_eq] using matching g c⟩

theorem count_doubles (g : Coloring 6 15) (cap : ∀ c,(fiber g c).card ≤ 2) :
    (univ.filter (fun c => 0 < (fiber g c).card)).card +
      (univ.filter (fun c => (fiber g c).card=2)).card = 15 := by
  have total : edges.card = ∑ c : Fin 15,(fiber g c).card :=
    card_eq_sum_card_fiberwise (f:=label g) (s:=edges) (t:=univ) (fun _ _ => mem_univ _)
  rw [show edges.card=15 by decide] at total
  have split (c : Fin 15) : (fiber g c).card =
      (if 0 < (fiber g c).card then 1 else 0) + (if (fiber g c).card=2 then 1 else 0) := by
    have := cap c
    split <;> split <;> omega
  conv_rhs at total => arg 2; ext c; rw [split c]
  rw [sum_add_distrib,← card_filter,← card_filter] at total
  exact total.symm

/-- A proper coloring on six selected vertices with thirteen colors and no
tripled color has exactly two doubled colors, in one of the four base orbits. -/
theorem thirteen (g : Coloring 6 15) (cap : ∀ c,(fiber g c).card ≤ 2)
    (palette : (univ.filter (fun c => 0 < (fiber g c).card)).card = 13) :
    ∃ a b : Fin 15, a ≠ b ∧ univ.filter (fun c => (fiber g c).card=2) = {a,b} ∧
      ∃ k : Fin 4, ∃ p : Equiv.Perm V, rename p (reps k) = {fiber g a, fiber g b} := by
  have total := count_doubles g cap
  rw [palette] at total
  have num : (univ.filter (fun c => (fiber g c).card=2)).card=2 := by omega
  obtain ⟨a,b,ne,ab⟩ := card_eq_two.mp num
  have both (c : Fin 15) (h : c ∈ ({a,b} : Finset (Fin 15))) : (fiber g c).card=2 :=
    by
      have h' : c ∈ univ.filter (fun d => (fiber g d).card=2) := ab.symm ▸ h
      exact (mem_filter.mp h').2
  have ra := both a (mem_insert_self _ _)
  have rb := both b (mem_insert_of_mem (mem_singleton_self _))
  have dis : Disjoint (fiber g a) (fiber g b) := by
    apply disjoint_left.mpr
    intro e ea eb
    exact ne ((mem_filter.mp ea).2.symm.trans (mem_filter.mp eb).2)
  have diff : fiber g a ≠ fiber g b := by
    intro eq
    obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (fiber g a).card)
    exact disjoint_left.mp dis he (eq ▸ he)
  exact ⟨a,b,ne,ab,normalize _ _ ra rb (fun _ h => two_ends h) (fun _ h => two_ends h)
    (matching g a) (matching g b) diff dis⟩

#print axioms thirteen
end WildSixShapes
