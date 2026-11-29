import MeanExact
import RegionalCuts
import MarkedNeighbors

namespace WildSieve.MeanSides
open Finset WildExact PartitionMoments MomentBounds SingleLeaf
variable {n : Nat}
local notation "V" => Fin (n+1)
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) := (inferInstance : LinearOrder (Fin m)).toDecidableEq

def regional (cap : Nat → Nat × Nat) (q a : Nat) := regionalUpper q a (min a (cap (q-3)).2)

def singlePass (n t W a b : Nat) :=
  let cap := LeafMomentBudget.policy (n+1) W a b
  let u := regional cap
  let val := fun q => u q (cap q).1
  let plain := ∑ j∈middle t,levelPriceWith u n t W a b j
  let marked := ∑ j∈middle t,markedCovered n t j*val (t-j)
  decide ((5*plain+120*marked+5760*markedWays (degree n t) t : Int)<48*(integerBounds cap 0 t 5).1)

theorem single_from_mean {t W : Nat} (g : Coloring n n) (odd : n%2=1) (even : t%2=0)
    (depth : 5≤t) (order : n=3*t+1) (x : V) (rx : Fin.last n≠x)
    (weight : W=RootLabelRegions.labelHigh (n+1) (3*t)) (ends : List Nat)
    (checked : LeafMomentBudget.checkBands (singlePass n t W) W ((W+2)/3) ends=true) : Upper g (2*t+1) := by
  classical
  let r := Fin.last n
  let B : Finset V := {r,x}
  let F := coloringFactor (augment odd g)
  let K := ordinaryScopes F B x 1
  let bad := ordinaryScopes F B r
  let H := bad 1
  let A := FilteredCuts.layouts H ∅ (univ : Finset (Free B))
  have rb : r∈B := by simp [B]
  have xb : x∈B := by simp [B]
  have bs : B.card=2 := card_pair rx
  have ws : Bᶜ.card=3*t := by rw [card_compl,Fintype.card_fin,bs]; omega
  have rain : Rainbow F B := fun c => by
    have e := ends_bound (F.invol c) B
    change (lowerEnds (F.f c) B).card≤1; omega
  have size : Fintype.card (Free B)=3*t := (Fintype.card_coe Bᶜ).trans ws
  obtain ⟨a,b,am,_,done,bound⟩ := LeafMomentBudget.select_policy F B r rb odd ws (by omega) weight (singlePass n t W) ends checked
  let cap := LeafMomentBudget.policy (n+1) W a b
  let u := regional cap
  let v := fun j => u j (cap j).1
  let price := levelPriceWith u n t W a b
  let low := (integerBounds cap 0 t 5).1
  have lower := five_lower H cap bound t univ (by simpa using size) depth
  have top (q) (U : Finset (Free B)) (sz : U.card=3*q) (d : Nat) (le : d≤(U.powersetCard 3∩H).card) :
      24*avoiding H U≤u q d :=
    regional_bound H U q d _ sz le (RootLabelRegions.probe_pair_degree F B r rb) (fun R rs => (bound _ R rs).2)
  have inRange (j) (hj : j∈middle t) : j≤t := by have e := mem_range.mp (mem_filter.mp hj).1; omega
  let simple := ∑ i : Events (middle t) bad,(A∩sealEvent (scope i)).card
  have plain : 576*simple≤∑ j∈middle t,price j := by
    dsimp only [simple]
    rw [sum_levels bad (middle t) (fun X => (A∩sealEvent X).card),mul_sum]
    exact sum_le_sum (fun j h => level_bound_with u F B r rb rain t W a b ws am bound top j (inRange j h))
  have check : 5*(∑ j∈middle t,price j)+120*(∑ j∈middle t,markedCovered n t j*v (t-j))+
      5760*(markedWays (degree n t) t : Int)<48*low := of_decide_eq_true done
  have budget : (simple : ℚ)+(∑ j∈middle t,(markedCovered n t j : ℚ)*(v (t-j)/24))+
      2*(markedWays (degree n t) t : ℚ)<2*((low : ℚ)/120) := by
    have ck : 5*(∑ j∈middle t,(price j : ℚ))+120*(∑ j∈middle t,(markedCovered n t j : ℚ)*v (t-j))+
        5760*(markedWays (degree n t) t : ℚ)<48*(low : ℚ) := by exact_mod_cast check
    have pl : 576*(simple : ℚ)≤∑ j∈middle t,(price j : ℚ) := by exact_mod_cast plain
    simp_rw [←mul_div_assoc]
    simp only [div_eq_mul_inv,←sum_mul]
    linarith only [ck,pl]
  have mass : (low : ℚ)/120≤(avoiding H (univ : Finset (Free B)) : ℚ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℚ)<120),mul_comm]; exact_mod_cast lower
  have mark (j U) (sz : U.card=3*j) := marked_bound K (degree n t) (scope_degree F B x xb bs t ws rain) j U sz
  obtain ⟨L,p,good⟩ := filtered_host_with t size bad K (scope_size F B r)
    (last_mark F B r x rx rfl t even (by omega) ws) (simple : ℚ) (markedCovered n t) (markedWays (degree n t) t)
    (by change (∑ i : Events (middle t) bad,((A∩sealEvent (scope i)).card : ℚ))≤(simple : ℚ)
        simp only [simple,Nat.cast_sum,le_refl])
    (fun j _ => markedCovered_bound F B r x rb xb bs t ws rain j) (mark t univ (by simpa using size))
    (fun j => (v j : ℚ)/24) (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
    (fun j _ U sz => by rw [le_div_iff₀ (by norm_num : (0:ℚ)<24),mul_comm]; exact_mod_cast top j U sz _ (bound j U sz).1)
    ((low : ℚ)/120) mass budget
  exact LeafGraph.upper_of_size g odd B rb bs t ws L p good

end WildSieve.MeanSides
