import Mathlib.Tactic.NormNum
import LeafHost
import LeafGraph

namespace WildSieve.LeafExact
open Finset WildExact
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq

def degree (n t u j : Nat) := if j=1 then shortDegree n 2 t u 1 else 0
def total (n t j : Nat) := totalFor n (3*t) 3 0 (3*j) (3*t)+totalFor n (3*t) 3 1 (3*j) (3*t)

private def passes (n t : Nat) (a : Array Nat) := (List.range (3*t+1)).all
  (fun u => decide (DegreeOK (degree n t) t a u)) && decide
  ((∑ j∈LeafSieve.levels t,total n t j * numerator t (LeafSieve.small t j) *
      tableAt a (3*t-3*LeafSieve.small t j)) < 2*ways t*tableAt a (3*t))

theorem scope_total {n t : Nat} (F : Factor (Fin (n+1)) (Fin n)) (B : Finset (Fin (n+1)))
    (r : Fin (n+1)) (rb : r∈B) (bs : B.card=3) (ws : Bᶜ.card=3*t) (rain : Rainbow F B) (j : Nat) :
    (ordinaryScopes F B r j).card≤total n t j := by
  have b := bound_gather (fun D => pullSides F B D (3*j)) (ordinaryD r)
    (fun D => totalFor n Bᶜ.card B.card D.card (3*j) Bᶜ.card) (fun D hd => by
      have sub : D⊆B := by
        simp only [ordinaryD,List.mem_cons,List.not_mem_nil,or_false] at hd
        rcases hd with rfl|rfl
        · exact empty_subset _
        · exact singleton_subset_iff.mpr rb
      simpa only [Fintype.card_fin] using pull_total F B D (3*j) rain sub)
  simpa [ordinaryScopes,ordinaryD,total,bs,ws] using b

theorem prescribed {n t : Nat} (g : Coloring n n) (odd : n%2=1) (ht : 0<t)
    (B : Finset (Fin (n+1))) (rb : Fin.last n∈B) (bs : B.card=3) (ws : Bᶜ.card=3*t)
    (a : Array Nat) (checks : passes n t a=true) : Upper g (2*t+2) := by
  classical
  let r := Fin.last n
  let F := coloringFactor (augment odd g)
  let bad := ordinaryScopes F B r
  have rain : Rainbow F B := by
    intro c
    have k := ends_bound (F.invol c) B
    change (lowerEnds (F.f c) B).card≤1
    omega
  have sz (j) (X) (hx : X∈bad j) : X.card=3*j := by
    obtain ⟨D,_,hd⟩ := (mem_gather _ _ _).mp hx
    exact (pull_mem.mp hd).1
  obtain ⟨loc,late⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨pos,budget⟩ := local_of_checks (degree n t) t a loc
  let v := tableAt a
  have tail : (∑ j∈LeafSieve.levels t,(total n t j : ℚ)*(sealWeight t (LeafSieve.small t j)*
      (v (3*t-3*LeafSieve.small t j) : ℚ))) < 2*(v (3*t) : ℚ) := by
    have scale (j) : (total n t j : ℚ)*(sealWeight t (LeafSieve.small t j)*(v (3*t-3*LeafSieve.small t j) : ℚ)) =
        (↑(total n t j*numerator t (LeafSieve.small t j)*v (3*t-3*LeafSieve.small t j)):ℚ)/(ways t:ℚ) := by
      simp only [sealWeight,numerator,div_eq_mul_inv,Nat.cast_mul]; ac_rfl
    simp only [scale,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
    rw [←div_eq_mul_inv,div_lt_iff₀ (show (0:ℚ)<ways t by exact_mod_cast ways_pos t)]
    have yes := of_decide_eq_true late
    have rwMul : 2*(v (3*t) : ℚ)*(ways t:ℚ) = ↑(2*ways t*v (3*t)) := by push_cast; ring
    rw [rwMul]
    exact_mod_cast yes
  obtain ⟨L,p,good⟩ := LeafSieve.common_host t ht ((Fintype.card_coe Bᶜ).trans ws) bad sz
    (fun u => shortDegree n 2 t u 1) (total n t)
    (fun U z hz => by simpa only [Fintype.card_fin] using ordinary_degree F B r 2 t rb bs ws rain U z hz 1)
    (fun j _ => scope_total F B r rb bs ws rain j) (fun u => (v u : ℚ)) pos
    (fun u p l => by simpa [shortLevels,degree,v] using budget u p l) tail
  exact LeafGraph.upper g odd B rb bs t ws L p good

open Lean Elab Term in
elab "leafTable%(" n:num "," t:num ")" : term =>
  return toExpr (comparisonTable (degree n.getNat t.getNat) t.getNat)

private theorem paired (n t : Nat) (odd : n%2=1) (ht : 0<t) (order : n=3*t+2)
    (a : Array Nat) (yes : passes n t a=true) :
    (∀ g : Coloring n n,Exact g (2*t+2)) ∧ (∀ g : Coloring (n+1) n,Exact g (2*t+2)) := by
  have bound : 2*t+2=(2*n+2)/3 := by omega
  rw [bound]
  apply exact_pair (by omega)
  intro g
  let F := coloringFactor (augment odd g)
  obtain ⟨B,rb,bs,_⟩ := rainbow_at_root F (Fin.last n) 2 (fun b lo hi => by
    simp only [Fintype.card_fin]
    have cases : b=1 ∨ b=2 := by omega
    rcases cases with rfl|rfl <;> norm_num <;> omega)
  have ws : Bᶜ.card=3*t := by rw [card_compl,Fintype.card_fin,bs]; omega
  rw [←bound]
  exact prescribed g odd ht B rb bs ws a yes

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem exact_K65_K66 : (∀ g : Coloring 65 65,Exact g 44) ∧ (∀ g : Coloring 66 65,Exact g 44) :=
  paired 65 21 (by decide) (by decide) (by decide) (leafTable%(65,21)) (by decide)

theorem exact_K71_K72 : (∀ g : Coloring 71 71,Exact g 48) ∧ (∀ g : Coloring 72 71,Exact g 48) :=
  paired 71 23 (by decide) (by decide) (by decide) (leafTable%(71,23)) (by decide)

#print axioms exact_K65_K66
#print axioms exact_K71_K72
end WildSieve.LeafExact
