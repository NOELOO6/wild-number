import SingleCuts
import Numeric
import Lean.Elab.Term

namespace WildSieve.SingleLeaf
open Finset WildExact
open LeafSieve (small)
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq

def covered (n t j : Nat) :=
  if j=2 then total n t 1*(n+3*((n+1)/2-3))/2
  else total n t j * markedWays (degree n t) j

def chargeDegree (n t u j : Nat) := if j=1 then degree n t u else 0

def budgetMass (n t : Nat) (v : Nat → Nat) :=
  (∑ j∈middle t,(total n t j*numerator t (small t j)*v (3*t-3*small t j) +
    covered n t j*ways (t-j)*v (3*t-3*j))) +
    2*markedWays (degree n t) t*v 0

def check (n t : Nat) (a : Array Nat) : Bool :=
  (List.range (3*t+1)).all (fun u => decide (DegreeOK (chargeDegree n t) t a u)) &&
    decide (budgetMass n t (tableAt a)<2*ways t*tableAt a (3*t))

theorem rational_tail (n t : Nat) (a : Array Nat)
    (passed : budgetMass n t (tableAt a)<2*ways t*tableAt a (3*t)) :
    (∑ j∈middle t,((total n t j : ℚ)*(sealWeight t (small t j)*(tableAt a (3*t-3*small t j) : ℚ)) +
      (covered n t j : ℚ)*(partWeight t j*(tableAt a (3*t-3*j) : ℚ)))) +
      2*(markedWays (degree n t) t : ℚ)*(partWeight t t*(tableAt a 0 : ℚ)) < 2*(tableAt a (3*t) : ℚ) := by
  let v := tableAt a
  have summand (j) : (total n t j : ℚ)*(sealWeight t (small t j)*(v (3*t-3*small t j) : ℚ)) +
      (covered n t j : ℚ)*(partWeight t j*(v (3*t-3*j) : ℚ)) =
      (↑(total n t j*numerator t (small t j)*v (3*t-3*small t j) +
        covered n t j*ways (t-j)*v (3*t-3*j)):ℚ)/(ways t : ℚ) := by
    simp only [sealWeight,numerator,partWeight,div_eq_mul_inv,Nat.cast_add,Nat.cast_mul,add_mul]
    ring
  change (∑ j∈middle t,(_+_)) + _ < _
  simp only [show tableAt a=v from rfl,summand,div_eq_mul_inv,←sum_mul,←Nat.cast_sum]
  have endTerm : 2*(markedWays (degree n t) t : ℚ)*(partWeight t t*(v 0 : ℚ)) =
      (↑(2*markedWays (degree n t) t*v 0):ℚ)*(ways t : ℚ)⁻¹ := by
    simp [partWeight,ways,Nat.cast_mul]; ring
  rw [endTerm,←add_mul,←Nat.cast_add,←div_eq_mul_inv,div_lt_iff₀ (show (0:ℚ)<ways t by exact_mod_cast ways_pos t)]
  have rhs : 2*(v (3*t) : ℚ)*(ways t:ℚ)=↑(2*ways t*v (3*t)) := by push_cast; ring
  rw [rhs]
  exact_mod_cast passed

theorem covered_bound (n t : Nat) (F : Factor (Fin (n+1)) (Fin n)) (B : Finset (Fin (n+1)))
    (r x : Fin (n+1)) (rb : r∈B) (xb : x∈B) (bs : B.card=2) (ws : Bᶜ.card=3*t)
    (rain : Rainbow F B) (j : Nat) :
    (∑ X∈ordinaryScopes F B r j,(markedLayouts (ordinaryScopes F B x 1) X).card)≤covered n t j := by
  let K := ordinaryScopes F B x 1
  let bad := ordinaryScopes F B r
  have allowed (U z) (hz : z∈U) := scope_degree F B x xb bs t ws rain U z hz
  have mark (j U) (sz : U.card=3*j) := marked_bound K (degree n t) allowed j U sz
  have cnt (j) := scope_count F B r rb bs t ws rain j
  have number : K.card≤total n t 1 := scope_count F B x xb bs t ws rain 1
  change (∑ X∈bad j,(markedLayouts K X).card)≤covered n t j
  by_cases two : j=2
  · subst j
    have chi := (marked_sixes F B r rb K (scope_size F B x 1)).trans
      (Nat.mul_le_mul_right _ number)
    exact (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by simpa [covered,bad,Nat.mul_comm] using chi)
  · rw [covered,if_neg two]
    apply (sum_le_sum (fun X hx => mark j X (scope_size F B r j X hx))).trans
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (cnt j)

theorem prescribed {n t : Nat} (g : Coloring n n) (odd : n%2=1) (even : t%2=0)
    (pos : 0<t) (order : n=3*t+1) (x : Fin (n+1)) (rx : Fin.last n ≠ x)
    (a : Array Nat) (yes : check n t a=true) : Upper g (2*t+1) := by
  classical
  let r := Fin.last n
  let B : Finset (Fin (n+1)) := {r,x}
  let F := coloringFactor (augment odd g)
  let K := ordinaryScopes F B x 1
  let bad := ordinaryScopes F B r
  have rb : r∈B := by simp [B]
  have xb : x∈B := by simp [B]
  have bs : B.card=2 := card_pair rx
  have ws : Bᶜ.card=3*t := by rw [card_compl,Fintype.card_fin,bs]; omega
  have rain : Rainbow F B := by
    intro c
    have e := ends_bound (F.invol c) B
    change (lowerEnds (F.f c) B).card≤1
    omega
  have allowed (U z) (hz : z∈U) := scope_degree F B x xb bs t ws rain U z hz
  have mark (j U) (sz : U.card=3*j) := marked_bound K (degree n t) allowed j U sz
  have cnt (j) := scope_count F B r rb bs t ws rain j
  obtain ⟨loc,tail⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨positive,budget⟩ := local_of_checks (chargeDegree n t) t a loc
  have freeSize : Fintype.card (Free B)=3*t := (Fintype.card_coe Bᶜ).trans ws
  obtain ⟨L,p,hp⟩ := certificate t freeSize bad K (scope_size F B r)
    (last_mark F B r x rx rfl t even pos ws) (degree n t) (total n t) (covered n t) (markedWays (degree n t) t)
    (scope_degree F B r rb bs t ws rain) (fun j _ => cnt j) (fun j _ => covered_bound n t F B r x rb xb bs ws rain j)
    (mark t univ (by simpa using freeSize)) (fun u => (tableAt a u : ℚ)) positive
    (fun u p lu => by simpa [shortLevels,chargeDegree] using budget u p lu)
    (rational_tail n t a (of_decide_eq_true tail))
  exact LeafGraph.upper_of_size g odd B rb bs t ws L p hp

open Lean Elab Term in
elab "singleTable%(" n:num "," t:num ")" : term =>
  return toExpr (comparisonTable (chargeDegree n.getNat t.getNat) t.getNat)

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem exact_K73_K74 : (∀ g : Coloring 73 73,Exact g 49) ∧ (∀ g : Coloring 74 73,Exact g 49) := by
  apply exact_pair (n:=73) (by decide)
  intro g
  exact prescribed (t:=24) g (by decide) (by decide) (by decide) (by decide) 0 (by decide)
    (singleTable%(73,24)) (by decide)

#print axioms exact_K73_K74
end WildSieve.SingleLeaf
