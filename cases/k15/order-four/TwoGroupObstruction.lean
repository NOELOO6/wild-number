import Mathlib.GroupTheory.OrderOfElement
import Lean.Elab.Tactic.Omega

namespace WildSymmetry

variable {G : Type*} [Group G]

/-- In a group with no element of order four, every element killed by a
power of two already squares to the identity. -/
theorem square_one_of_no_order_four (noFour : ∀ x : G, orderOf x ≠ 4)
    (g : G) (k : Nat) (h : g^(2^k) = 1) : g^2 = 1 := by
  induction k generalizing g with
  | zero =>
    simp at h
    simp [h]
  | succ k ih =>
    have h2 : (g^2)^(2^k) = 1 := by
      simpa [← pow_mul, Nat.pow_succ, Nat.mul_comm] using h
    have four : g^4 = 1 := by simpa [← pow_mul] using ih (g^2) h2
    have divides : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one four
    have bound : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) divides
    have neq := noFour g
    have two : orderOf g ∣ 2 := by
      generalize q : orderOf g = n at *
      have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
      rcases cases with rfl|rfl|rfl|rfl <;> first | decide | contradiction
    exact orderOf_dvd_iff_pow_eq_one.mp two

/-- The residual symmetry group is abelian. -/
theorem commute_of_two_power_orders (noFour : ∀ x : G, orderOf x ≠ 4)
    (twoPower : ∀ x : G, ∃ k : Nat, x^(2^k) = 1) (a b : G) : a*b = b*a := by
  have inv_eq (x : G) : x⁻¹ = x := by
    obtain ⟨k,h⟩ := twoPower x
    have sq := square_one_of_no_order_four noFour x k h
    exact inv_eq_of_mul_eq_one_left (by simpa [pow_two] using sq)
  calc
    a*b = (a*b)⁻¹ := (inv_eq _).symm
    _ = b⁻¹*a⁻¹ := by simp
    _ = b*a := by rw [inv_eq a, inv_eq b]
/-- Common fixed vertices, the three sizes of the two-point-orbit classes,
and the number of regular four-orbits. These are all possibilities left
after excluding involutions with six or eight fixed vertices. -/
def kleinTypes : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0,0,0,0,4), (0,0,0,2,3), (0,0,1,1,3), (0,0,2,2,2), (0,1,1,2,2),
   (0,2,2,2,1), (2,0,0,1,3), (2,1,1,1,2), (4,0,0,0,3)]

set_option maxHeartbeats 4000000 in
theorem klein_types_exhaustive (f a b c v : Nat) (ab : a ≤ b) (bc : b ≤ c)
    (vertices : f+2*(a+b+c)+4*v=16)
    (ha : f+2*a=0 ∨ f+2*a=2 ∨ f+2*a=4)
    (hb : f+2*b=0 ∨ f+2*b=2 ∨ f+2*b=4)
    (hc : f+2*c=0 ∨ f+2*c=2 ∨ f+2*c=4) :
    (f,a,b,c,v) ∈ kleinTypes := by
  let bounded : ∀ (f : Fin 5) (a b c : Fin 3) (v : Fin 5),
      a.val ≤ b.val → b.val ≤ c.val →
      f.val+2*(a.val+b.val+c.val)+4*v.val=16 →
      (f.val+2*a.val=0 ∨ f.val+2*a.val=2 ∨ f.val+2*a.val=4) →
      (f.val+2*b.val=0 ∨ f.val+2*b.val=2 ∨ f.val+2*b.val=4) →
      (f.val+2*c.val=0 ∨ f.val+2*c.val=2 ∨ f.val+2*c.val=4) →
      (f.val,a.val,b.val,c.val,v.val) ∈ kleinTypes := by native_decide
  exact bounded ⟨f,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
    ⟨v,by omega⟩ ab bc vertices ha hb hc

/-- Once all Klein actions are excluded, the order obstruction leaves only
    the identity and at most one involution. -/
theorem card_le_two_after_klein [Fintype G]
    (noFour : ∀ x : G, orderOf x ≠ 4)
    (twoPower : ∀ x : G, ∃ k : Nat, x^(2^k) = 1)
    (noPair : ∀ a b : G, a ≠ 1 → b ≠ 1 → a^2 = 1 → b^2 = 1 →
      a*b = b*a → a = b) : Fintype.card G ≤ 2 := by
  classical
  let mark (x : G) : Bool := decide (x = 1)
  have sq (x : G) : x^2 = 1 := by
    obtain ⟨k, h⟩ := twoPower x
    exact square_one_of_no_order_four noFour x k h
  have inj : Function.Injective mark := by
    intro a b h
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · exact ha.trans hb.symm
    · simp [mark, ha, hb] at h
    · simp [mark, ha, hb] at h
    · exact noPair a b ha hb (sq a) (sq b) (commute_of_two_power_orders noFour twoPower a b)
  simpa using Fintype.card_le_of_injective mark inj

theorem free_klein_totals :
    96375150052368 + 50874161401896 = 147249311454264 ∧
    393933059063808 + 202212017995776 = 596145077059584 := by decide

#print axioms card_le_two_after_klein
#print axioms free_klein_totals

end WildSymmetry
