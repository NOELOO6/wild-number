import FilteredMarks
import FourthMoment
import LeafMomentBudget

namespace WildSieve.SingleLeaf
open Finset WildExact PartitionMoments MomentBounds

private def bill (n t : Nat) (v : Nat → Nat) :=
  5*(∑ j∈middle t,total n t j*(v j*v (t-j))) + 120*(∑ j∈middle t,covered n t j*v (t-j)) +
    5760*markedWays (degree n t) t

def momentCheck (n t W a b : Nat) :=
  let cap := LeafMomentBudget.policy (n+1) W a b
  decide ((bill n t (fun j => fourthUpper j (cap j).1) : Int)<48*(integerBounds cap 0 t 5).1)

private theorem rational_price (n t W a b : Nat) (done : momentCheck n t W a b=true) :
    let cap := LeafMomentBudget.policy (n+1) W a b
    let v := fun j => fourthUpper j (cap j).1
    let cost := fun j => (v j : ℚ)/24
    (∑ j∈middle t,(total n t j : ℚ)*(cost j*cost (t-j))) +
      (∑ j∈middle t,(covered n t j : ℚ)*cost (t-j)) + 2*(markedWays (degree n t) t : ℚ) <
        2*((integerBounds cap 0 t 5).1 : ℚ)/120 := by
  let cap := LeafMomentBudget.policy (n+1) W a b
  let v := fun j => fourthUpper j (cap j).1
  have h : (bill n t v : Int)<48*(integerBounds cap 0 t 5).1 := of_decide_eq_true done
  have rat : (bill n t v : ℚ)<48*((integerBounds cap 0 t 5).1 : ℚ) := by exact_mod_cast h
  have plain (j) : (total n t j : ℚ)*((v j/24 : ℚ)*(v (t-j)/24 : ℚ))=
      ((total n t j : ℚ)*(v j*v (t-j)))/576 := by ring
  have marked (j) : (covered n t j : ℚ)*(v (t-j)/24 : ℚ)=(covered n t j*v (t-j) : ℚ)/24 := by ring
  change (∑ j∈middle t,(total n t j : ℚ)*((v j/24 : ℚ)*(v (t-j)/24 : ℚ))) +
      (∑ j∈middle t,(covered n t j : ℚ)*(v (t-j)/24 : ℚ))+_ < _
  rw [sum_congr rfl (fun j _ => plain j),sum_congr rfl (fun j _ => marked j)]
  simp only [div_eq_mul_inv,←sum_mul]
  unfold bill at rat
  push_cast at rat
  linarith only [rat]

local instance (priority := 2000) {n : Nat} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

theorem prescribed_moments {n t W : Nat} (g : Coloring n n) (odd : n%2=1) (even : t%2=0)
    (depth : 5≤t) (order : n=3*t+1) (x : Fin (n+1)) (rx : Fin.last n≠x)
    (weight : W=RootLabelRegions.labelHigh (n+1) (3*t)) (ends : List Nat)
    (checked : LeafMomentBudget.checkBands (momentCheck n t W) W ((W+2)/3) ends=true) : Upper g (2*t+1) := by
  classical
  let r := Fin.last n
  let B : Finset (Fin (n+1)) := {r,x}
  let F := coloringFactor (augment odd g)
  let K := ordinaryScopes F B x 1
  let bad := ordinaryScopes F B r
  let H := bad 1
  have rb : r∈B := by simp [B]
  have xb : x∈B := by simp [B]
  have bs : B.card=2 := card_pair rx
  have ws : Bᶜ.card=3*t := by rw [card_compl,Fintype.card_fin,bs]; omega
  have rain : Rainbow F B := fun c => by
    have e := ends_bound (F.invol c) B
    change (lowerEnds (F.f c) B).card≤1
    omega
  have orderV : Fintype.card (Free B)=3*t := (Fintype.card_coe Bᶜ).trans ws
  obtain ⟨a,b,_,_,done,bound⟩ := LeafMomentBudget.select_policy F B r rb odd ws (by omega) weight (momentCheck n t W) ends checked
  let cap := LeafMomentBudget.policy (n+1) W a b
  let v := fun j => fourthUpper j (cap j).1
  let cost := fun j => (v j : ℚ)/24
  let val := (integerBounds cap 0 t 5).1
  have low := five_lower H cap bound t univ (by simpa using orderV) depth
  have mass : (val : ℚ)/120≤(avoiding H (univ : Finset (Free B)) : ℚ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℚ)<120),mul_comm]; exact_mod_cast low
  have mark (j U) (sz : U.card=3*j) := marked_bound K (degree n t) (scope_degree F B x xb bs t ws rain) j U sz
  have cnt (j) := scope_count F B r rb bs t ws rain j
  obtain ⟨L,p,good⟩ := filtered_host t orderV bad K (scope_size F B r)
    (last_mark F B r x rx rfl t even (by omega) ws) (total n t) (covered n t) (markedWays (degree n t) t)
    cnt (fun j _ => covered_bound n t F B r x rb xb bs ws rain j) (mark t univ (by simpa using orderV)) cost
    (fun j _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
    (fun j _ U sz => by
      have u := fourth_upper H U j _ sz (bound j U sz).1 (RootLabelRegions.probe_pair_degree F B r rb)
      change _≤(v j : ℚ)/24
      rw [le_div_iff₀ (by norm_num : (0:ℚ)<24),mul_comm]; exact_mod_cast u)
    ((val : ℚ)/120) mass (by simpa only [mul_div_assoc] using rational_price n t W a b done)
  exact LeafGraph.upper_of_size g odd B rb bs t ws L p good

end WildSieve.SingleLeaf
