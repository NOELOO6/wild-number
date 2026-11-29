import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fintype.Card

namespace WildGroups

/-- Counts of the two residents and the one visitor determine both cut bits. -/
theorem separate_bits {a b c d : Bool} (h : 2*a.toNat+b.toNat=2*c.toNat+d.toNat) :
    a=c ∧ b=d := by revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem cut_translation (side : Int → Bool) (c d : Int)
    (counts : ∀ x, 2*(side x).toNat+(side (x+d)).toNat =
      2*(side (c-x)).toNat+(side (c-x+d)).toNat) (x : Int) :
    side x = side (x+(d+d)) := by
  have first := (separate_bits (counts x)).1
  have second := (separate_bits (counts (c-x-d))).2
  rw [show c-x-d+d=c-x by omega, show c-(c-x-d)+d=x+(d+d) by omega] at second
  exact first.trans second

/-- Lift the cut indicator on 2k+1 cyclic teams to a periodic function on
the integers. Moving one visitor by k+1 makes every closed cut constant. -/
theorem cyclic_teams (k : Nat) (side : Int → Bool) (c : Int)
    (period : ∀ x, side (x+(2*(k:Int)+1))=side x)
    (counts : ∀ x, 2*(side x).toNat+(side (x+(k+1:Int))).toNat =
      2*(side (c-x)).toNat+(side (c-x+(k+1:Int))).toNat) (i : Nat) :
    side (i:Int) = side 0 := by
  have next (x : Int) : side x = side (x+1) := by
    have h := cut_translation side c (k+1) counts x
    rw [show x+((k+1:Int)+(k+1))=(x+1)+(2*k+1) by omega,period] at h
    exact h
  induction i with
  | zero => simp
  | succ i ih => exact (next i).symm.trans ih

/-- In coordinates based at its unique fixed point, a partner normalizing a
regular group acts by a fixed-point-free involutory automorphism. -/
theorem regular_partner {G : Type*} [Group G] [Finite G] (p : G →* G)
    (inv : Function.Involutive p) (fixed : ∀ x, p x=x → x=1) :
    (∀ x, p x=x⁻¹) ∧ ∀ x y : G, x*y=y*x := by
  let delta (x : G) := x * (p x)⁻¹
  have inj : Function.Injective delta := by
    intro x y eq
    have h : x⁻¹*y = (p x)⁻¹*p y := by
      have h := congrArg (fun a : G => x⁻¹*a*p y) eq
      simpa [delta,mul_assoc] using h.symm
    have hf := fixed (x⁻¹*y) (by rw [map_mul,map_inv,←h])
    exact (inv_mul_eq_one.mp hf)
  have inverse (x : G) : p x=x⁻¹ := by
    obtain ⟨a,rfl⟩ := Finite.surjective_of_injective inj x
    simp [delta,inv a]
  refine ⟨inverse,fun x y => ?_⟩
  have h := map_mul p x⁻¹ y⁻¹
  simpa [inverse] using h.symm

#print axioms cut_translation
#print axioms cyclic_teams
#print axioms regular_partner
end WildGroups
