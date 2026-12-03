import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

namespace WildProjectionLift
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private abbrev Bit := ZMod 2
private def delta (v x : V) : Bit := if v = x then 1 else 0

/-- Orienting an edge adds a unit charge at one endpoint and removes it at the other. -/
def boundary (s t : E → V) (a : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, a e * (delta (t e) v - delta (s e) v)

omit [Fintype V] [DecidableEq E] in
private theorem add_flow (s t : E → V) (a b : E → Bit) (x : V) :
    boundary s t (fun e => a e + b e) x = boundary s t a x + boundary s t b x := by
  simp [boundary, add_mul, sum_add_distrib]

omit [Fintype V] in
private theorem unit_flow (s t : E → V) (e : E) (x : V) :
    boundary s t (fun f => if f = e then 1 else 0) x = delta (t e) x - delta (s e) x := by
  simp [boundary, ite_mul]

omit [Fintype V] in
private theorem path_flow (s t : E → V) {r v : V}
    (p : Relation.ReflTransGen (fun u w => ∃ e, (s e = u ∧ t e = w) ∨ (t e = u ∧ s e = w)) r v) :
    ∃ a : E → Bit, ∀ x, boundary s t a x = delta v x - delta r x := by
  induction p with
  | refl => exact ⟨fun _ => 0, by simp [boundary]⟩
  | tail _ edge ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨e, ⟨hs, ht⟩ | ⟨ht, hs⟩⟩ := edge
    · exact ⟨fun f => a f + (if f = e then 1 else 0), fun x => by
        rw [add_flow, ha, unit_flow, hs, ht]; ring⟩
    · refine ⟨fun f => a f + (if f = e then -1 else 0), fun x => ?_⟩
      rw [add_flow, ha]
      have h : boundary s t (fun f => if f = e then -1 else 0) x = -(delta (t e) x - delta (s e) x) := by
        simp only [boundary, ite_mul, neg_one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      rw [h, hs, ht]; ring

/-- On a connected component of the row-component multigraph, feasible edge phases are
exactly the charges of even total parity. Parallel edges are allowed. -/
theorem feasible_iff (s t : E → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (fun u w => ∃ e, (s e = u ∧ t e = w) ∨ (t e = u ∧ s e = w)) r v)
    (q : V → ZMod 2) :
    (∃ a, ∀ x, boundary s t a x = q x) ↔ ∑ v, q v = 0 := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    simp_rw [← ha, boundary, mul_sub]
    rw [sum_comm]
    simp [sum_sub_distrib, ← mul_sum, delta]
  · intro hq
    choose a ha using fun v => path_flow s t (conn v)
    refine ⟨fun e => ∑ v, q v * a v e, fun x => ?_⟩
    unfold boundary
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
    change ∑ v, q v * boundary s t (a v) x = q x
    simp_rw [ha, mul_sub]
    simp [sum_sub_distrib, ← sum_mul, hq, delta, mul_ite]

private def offRoot (s t : E → V) (r : V) :
    (E → Bit) →+ ({v : V // v ≠ r} → Bit) where
  toFun a := fun x => boundary s t a x
  map_zero' := by ext; simp [boundary]
  map_add' a b := by ext; apply add_flow

/-- A prescribed feasible boundary on a connected multigraph leaves one free
binary choice for every edge outside a spanning tree. The missing root charge
is determined by the total. The multiplication form also covers a singleton. -/
theorem count_phases (s t : E → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (fun u w => ∃ e, (s e = u ∧ t e = w) ∨ (t e = u ∧ s e = w)) r v)
    (q : {v : V // v ≠ r} → ZMod 2) :
    Nat.card {a : E → ZMod 2 // (fun x : {v : V // v ≠ r} => boundary s t a x) = q} *
      2 ^ (Fintype.card V - 1) = 2 ^ Fintype.card E := by
  classical
  let f := offRoot s t r
  have onto : Function.Surjective f := by
    intro y
    let b : V → Bit := fun v => if h : v ≠ r then y ⟨v,h⟩ else 0
    let z : V → Bit := fun v => b v - (∑ w, b w) * delta r v
    have zero : ∑ v, z v = 0 := by simp [z, sum_sub_distrib, ← mul_sum, delta]
    obtain ⟨a,ha⟩ := (feasible_iff s t r conn z).2 zero
    refine ⟨a,funext fun v => ?_⟩
    change boundary s t a v = _
    rw [ha]
    simp [z,b,delta,v.property,Ne.symm v.property]
  have eqf := Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective onto q)
  change Nat.card {a : E → Bit // f a = q} = Nat.card f.ker at eqf
  change Nat.card {a : E → Bit // f a = q} * _ = _
  rw [eqf]
  have main := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv] at main
  simpa only [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl (fun v : V => v = r), Fintype.card_subtype_eq] using main

#print axioms feasible_iff
#print axioms count_phases
end WildProjectionLift
