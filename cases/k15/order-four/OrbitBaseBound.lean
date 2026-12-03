import FixedVertexBound
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.BigOperators

namespace WildOrbitBound
open Finset
variable {G X : Type*} [CommGroup G] [Fintype G] [MulAction G X]
  [Fintype X] [DecidableEq X]

def orbitSet (G : Type*) {X : Type*} [Group G] [Fintype G] [MulAction G X]
    [DecidableEq X] (x : X) : Finset X := univ.image (fun g : G => g • x)

omit [Fintype X] in
theorem fixes_orbit {g : G} {x y : X} (h : g • x=x) (hy : y ∈ orbitSet G x) :
    g • y=y := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  rw [← mul_smul,mul_comm g k,mul_smul,h]

/-- Evaluating one point from each selected orbit separates the whole group
as soon as the orbit union exceeds the largest nonidentity fixed set. -/
theorem card_le_orbit_product (bound : Nat)
    (few : ∀ g : G, g ≠ 1 → (univ.filter (fun x : X => g • x=x)).card ≤ bound)
    (S : Finset X) (large : bound < (S.biUnion (orbitSet G)).card) :
    Fintype.card G ≤ ∏ x : S, (orbitSet G x.val).card := by
  classical
  let eval : G → (∀ x : S, ↥(orbitSet G x.val)) :=
    fun g x => ⟨g • x.val, mem_image.mpr ⟨g,mem_univ _,rfl⟩⟩
  have inj : Function.Injective eval := by
    intro g h eq
    have same (x : S) : g • x.val=h • x.val :=
      congrArg Subtype.val (congrFun eq x)
    by_contra ne
    have diff : h⁻¹*g ≠ 1 := by
      intro equal
      apply ne
      simpa using congrArg (fun z : G => h*z) equal
    have incl : S.biUnion (orbitSet G) ⊆ univ.filter (fun x : X => (h⁻¹*g) • x=x) := by
      intro y hy
      obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
      apply mem_filter.mpr
      refine ⟨mem_univ _, fixes_orbit (x:=x) ?_ hy⟩
      rw [mul_smul,same ⟨x,hx⟩,inv_smul_smul]
    exact (not_lt_of_ge ((Finset.card_le_card incl).trans (few _ diff))) large
  simpa only [Fintype.card_pi, Fintype.card_coe] using Fintype.card_le_of_injective eval inj

theorem product_of_short_orbits (xs : List Nat) (small : xs.sum ≤ 4) :
    xs.prod ≤ max 1 xs.sum := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    simp only [List.sum_cons] at small ⊢
    simp only [List.prod_cons]
    have h := ih (by omega)
    have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> omega

#print axioms card_le_orbit_product
end WildOrbitBound
