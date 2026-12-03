import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace WildFixedAxis

open MulAction

/-- On each orbit, write a point as a translate of an origin and reverse the
translation. Commutativity makes the result independent of its representative. -/
theorem reverse_action (G X : Type*) [CommGroup G] [MulAction G X] (mark : X) :
    ∃ r : Equiv.Perm X, Function.Involutive r ∧ r mark = mark ∧
      ∀ (g : G) (x : X), r (g • x) = g⁻¹ • r x := by
  classical
  let cls : X → orbitRel.Quotient G X := Quotient.mk (orbitRel G X)
  let origin (q : orbitRel.Quotient G X) := if q = cls mark then mark else q.out
  let base (x : X) := origin (cls x)
  have origin_cls (q : orbitRel.Quotient G X) : cls (origin q) = q := by
    by_cases h : q = cls mark
    · simp [origin,h]
    · simp [cls, origin, h]
  have same (g : G) (x : X) : base (g • x) = base x := by
    apply congrArg origin
    exact Quotient.sound (show g • x ∈ orbit G x from ⟨g, rfl⟩)
  have existsRep (x : X) : ∃ g : G, g • base x = x := by
    exact Quotient.exact (origin_cls (cls x)).symm
  choose rep hrep using existsRep
  let f (x : X) := (rep x)⁻¹ • base x
  have eval (x : X) (g : G) (h : g • base x = x) : f x = g⁻¹ • base x := by
    change (rep x)⁻¹ • base x = _
    apply inv_smul_eq_iff.mpr
    calc
      base x = g⁻¹ • (g • base x) := (inv_smul_smul g _).symm
      _ = g⁻¹ • (rep x • base x) := congrArg (g⁻¹ • ·) (h.trans (hrep x).symm)
      _ = rep x • (g⁻¹ • base x) := by rw [smul_smul, smul_smul, mul_comm]
  have refl (x : X) : f (f x) = x := by
    have hb : base (f x) = base x := by
      change base ((rep x)⁻¹ • base x) = base x
      rw [same, ← same (rep x) (base x), hrep]
    rw [eval (f x) (rep x)⁻¹ (by rw [hb]), inv_inv, hb, hrep]
  have center : base mark = mark := by simp [base,origin]
  have fixed : f mark = mark := by rw [eval mark 1 (by simp [center])]; simp [center]
  refine ⟨Function.Involutive.toPerm f refl, refl, fixed, ?_⟩
  intro g x
  change f (g • x) = g⁻¹ • f x
  rw [eval (g • x) (g * rep x) (by rw [same, mul_smul, hrep])]
  simp only [mul_inv_rev, same, f, smul_smul, mul_comm]

/-- Reversing the signed permutation of moving endpoints exchanges the
two axis stars and respects the involution pairing the endpoints. -/
theorem reverse_stars {X : Type*} (p z : Equiv.Perm X) (mark : X)
    (comm : p * z = z * p) (pair : z⁻¹ = z) :
    ∃ r : Equiv.Perm X, Function.Involutive r ∧ r mark = mark ∧
      (∀ x, r (p x) = p.symm (r x)) ∧ (∀ x, r (z x) = z (r x)) := by
  let s : Set (Equiv.Perm X) := {p,z}
  have ab : ∀ x ∈ s, ∀ y ∈ s, x*y=y*x := by
    intro x hx y hy
    rcases (show x=p ∨ x=z from hx) with rfl | rfl <;>
      rcases (show y=_ ∨ y=_ from hy) with rfl | rfl <;> first | rfl | exact comm | exact comm.symm
  let H := Subgroup.closure s
  letI : CommGroup H := Subgroup.closureCommGroupOfComm ab
  let a : H := ⟨p, Subgroup.subset_closure (by left; rfl)⟩
  let b : H := ⟨z, Subgroup.subset_closure (by right; rfl)⟩
  obtain ⟨r,hr,hm,h⟩ := reverse_action H X mark
  refine ⟨r,hr,hm,h a,?_⟩
  intro x
  change r (b • x) = z (r x)
  rw [h]
  change (z⁻¹ : Equiv.Perm X) (r x) = z (r x)
  rw [pair]

#print axioms reverse_stars
end WildFixedAxis
