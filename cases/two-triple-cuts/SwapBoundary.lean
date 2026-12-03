import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter

namespace WildSwapBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def Closed (f : V → V) (S : Finset V) : Prop := ∀ u ∈ S, f u ∈ S
def exits (f : V → V) (S : Finset V) := S.filter (fun u => f u ∉ S)

/-- Exchange x inside the old cut with y outside it. The new cut closes
precisely when its two crossing matching edges had inside ends x and f y,
with f y distinct from x. -/
theorem close_iff (f : V → V) (inv : Function.Involutive f) (move : ∀ v, f v ≠ v)
    (S : Finset V) (x y : V) (hx : x ∈ S) (hy : y ∉ S) :
    Closed f (insert y (S.erase x)) ↔ f y ≠ x ∧ exits f S = {x, f y} := by
  let T := insert y (S.erase x)
  have memT (v : V) : v ∈ T ↔ v=y ∨ v≠x ∧ v∈S := by simp [T]
  have xy : x ≠ y := fun h => hy (h ▸ hx)
  constructor
  · intro closed
    have yy := (memT (f y)).mp (closed y (by simp))
    have fy := yy.resolve_left (move y)
    have out : f x ∉ S := by
      intro inside
      have ht : f x ∈ T := (memT _).2 (Or.inr ⟨move x,inside⟩)
      have xx := (memT _).1 (inv x ▸ closed (f x) ht)
      exact xx.elim xy (fun h => h.1 rfl)
    refine ⟨fy.1, ?_⟩
    ext u
    simp only [exits, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hu,hout⟩
      by_cases h : u=x
      · exact Or.inl h
      · have hfu := (memT _).mp (closed u ((memT _).2 (Or.inr ⟨h,hu⟩)))
        rcases hfu with eq|⟨_,contra⟩
        · exact Or.inr ((inv u).symm.trans (congrArg f eq))
        · exact False.elim (hout contra)
    · rintro (rfl|rfl)
      · exact ⟨hx,out⟩
      · exact ⟨fy.2,by rw [inv y]; exact hy⟩
  · rintro ⟨neq, h⟩ u hu
    have fy : f y ∈ S := (mem_filter.mp (show f y ∈ exits f S by simp [h])).1
    rcases (memT _).1 hu with rfl | ⟨ux,us⟩
    · exact (memT _).2 (Or.inr ⟨neq,fy⟩)
    · by_cases uy : u=f y
      · exact (memT _).2 (Or.inl (uy ▸ inv y))
      · have safe : f u ∈ S := by
          by_cases inside : f u ∈ S
          · exact inside
          · have e : u ∈ exits f S := mem_filter.mpr ⟨us,inside⟩
            simp [h,ux,uy] at e
        have fx : f x ∉ S := (mem_filter.mp (show x ∈ exits f S by simp [h])).2
        exact (memT _).2 (Or.inr ⟨fun eq => fx (((inv u).symm.trans (congrArg f eq)) ▸ us), safe⟩)

/-- With the two inside ends named, exactly the two crosswise swaps close
the cut. This includes the impossibility of sealing an original cut of any
other positive size. -/
theorem two_swaps (f : V → V) (inv : Function.Involutive f) (move : ∀ v, f v ≠ v)
    (S : Finset V) (a b x y : V) (ab : a ≠ b) (h : exits f S = {a,b})
    (hx : x ∈ S) (hy : y ∉ S) :
    Closed f (insert y (S.erase x)) ↔ (x=a ∧ y=f b) ∨ (x=b ∧ y=f a) := by
  rw [close_iff f inv move S x y hx hy, h]
  constructor
  · rintro ⟨ne, pair⟩
    have xab : x=a ∨ x=b := by simpa using (show x ∈ ({a,b} : Finset V) by rw [pair]; simp)
    have yab : f y=a ∨ f y=b := by simpa using (show f y ∈ ({a,b} : Finset V) by rw [pair]; simp)
    rcases xab with rfl|rfl
    · exact Or.inl ⟨rfl,(inv y).symm.trans (congrArg f (yab.resolve_left ne))⟩
    · exact Or.inr ⟨rfl,(inv y).symm.trans (congrArg f (yab.resolve_right ne))⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp [inv b,Ne.symm ab]
    · simp [inv a,ab,pair_comm]

/-- Any two components of at least three triples in an order divisible by
three give a linear lower bound in the total number of triples. -/
theorem repair_budget (a b : Nat) (aa : 3 ≤ a) (bb : 3 ≤ b) :
    17*(a+b)-41 ≤ (3*a)*(3*b) - (2*a-1)*(2*b-2) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le aa
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le bb
  have ha : 2*(3+u)-1 = 5+2*u := by omega
  have hb : 2*(3+v)-2 = 4+2*v := by omega
  rw [ha,hb]
  have poly : (3*(3+u))*(3*(3+v)) =
      (5+2*u)*(4+2*v) + (61+17*u+17*v) + (2*u+5*u*v) := by ring
  rw [poly]
  omega

/-- The minimum repair budget when the two components have at least three
triples each and seventeen triples in total. The root is on side a. -/
theorem repair_budget_51 (a b : Nat) (aa : 3 ≤ a) (bb : 3 ≤ b) (total : a+b=17) :
    248 ≤ (3*a)*(3*b) - (2*a-1)*(2*b-2) := by
  have h := repair_budget a b aa bb
  simpa only [total] using h

#print axioms close_iff
#print axioms two_swaps
#print axioms repair_budget
#print axioms repair_budget_51
end WildSwapBoundary
