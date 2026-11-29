import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Nat.Basic

namespace WildGroups
variable {G : Type*} [Group G]

def reflect (c x : G) := c*x⁻¹*c

theorem reflect_twice (c : G) : Function.Involutive (reflect c) := by
  intro x
  simp [reflect,mul_assoc]

/-- The two power maps are mutual inverses on any group of exponent dividing 2k+1.
Only powers of one element are commuted. -/
theorem square_inverse (k : Nat) (order : ∀ y : G, y^(2*k+1)=1)
    (x : G) : (x^2)^(k+1)=x ∧ (x^(k+1))^2=x := by
  have pow : x^((2*k+1)+1)=x := by rw [pow_succ,order,one_mul]
  constructor
  · rw [←pow_mul, show 2*(k+1)=2*k+1+1 by omega]; exact pow
  · rw [←pow_mul, show (k+1)*2=2*k+1+1 by omega]; exact pow

theorem square_bijective (k : Nat) (order : ∀ y : G, y^(2*k+1)=1) :
    Function.Bijective (fun x : G => x^2) := by
  constructor
  · intro a b eq
    exact (square_inverse k order a).1.symm.trans
      ((congrArg (fun v : G => v^(k+1)) eq).trans (square_inverse k order b).1)
  · intro y
    exact ⟨y^(k+1),(square_inverse k order y).2⟩

theorem reflect_eq_iff (x y c : G) :
    reflect c x=y ↔ (x⁻¹*c)^2=x⁻¹*y := by
  simp [reflect,pow_two,mul_assoc]

theorem unique_reflection (k : Nat) (order : ∀ y : G, y^(2*k+1)=1)
    (x y : G) : ∃! c, reflect c x=y := by
  obtain ⟨a,ha⟩ := (square_bijective k order).2 (x⁻¹*y)
  refine ⟨x*a,(reflect_eq_iff _ _ _).mpr (by simpa using ha),?_⟩
  intro d hd
  have same := (square_bijective k order).1 (((reflect_eq_iff _ _ _).mp hd).trans ha.symm)
  simpa [mul_assoc] using congrArg (fun v => x*v) same

theorem unique_bye (k : Nat) (order : ∀ y : G, y^(2*k+1)=1)
    (x c : G) : reflect c x=x ↔ c=x := by
  constructor
  · intro h
    exact (unique_reflection k order x x).unique h (by simp [reflect])
  · rintro rfl
    simp [reflect]

/-- In a quotient of order three the home coset is fixed, and the other
two cosets are exchanged. The formula also applies to nonabelian groups. -/
theorem quotient_partner {A : Type*} [AddCommGroup A] (q : G → A)
    (hom : ∀ a b, q (a*b)=q a+q b) (c x : G) :
    q (reflect c x)=q c-q x+q c := by
  have hz : q 1=0 := by
    have h := hom 1 1
    simp only [one_mul] at h
    exact (add_eq_left.mp h.symm)
  have hinv : q x⁻¹= -q x := by
    apply eq_neg_of_add_eq_zero_left
    rw [←hom,inv_mul_cancel,hz]
  simp [reflect,hom,hinv,sub_eq_add_neg]

#print axioms unique_reflection
#print axioms unique_bye
#print axioms quotient_partner
end WildGroups
