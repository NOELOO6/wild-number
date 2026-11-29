import SingleCuts
import WeightedLayouts
import IntegerMoments
import FreeRootTriples
import LeafExact

namespace WildSieve.LeafMomentBudget
open Finset RootLabelRegions MomentBounds PartitionMoments WildExact

/-- The two endpoints can be checked once for a whole interval of possible
    sizes of the forbidden family. Fast binomial coefficients keep the
    finite integer calculation small in the kernel. -/
def policy (N W a b q : Nat) : Nat × Nat :=
  let u := 3*q
  let lo := u*u-u*(N/2)
  let hi := min W (min (Nat.fast_choose u 2) (u*u+Nat.fast_choose (N-1-u) 2-u*(N/2)))
  (max ((lo+2)/3) (lo-(W-a)),min (Nat.fast_choose u 3) (min hi (b-((W-hi+2)/3))))

private theorem policy_bounds (N W a b m q : Nat) (low : a≤m) (high : m≤b) :
    (policy N W a b q).1≤(regionCap N W m (3*q)).1 ∧ (regionCap N W m (3*q)).2≤(policy N W a b q).2 := by
  simp only [policy,regionCap,labelLow,labelHigh,←Nat.choose_eq_fast_choose]
  omega

def charge (t : Nat) (num v : Nat → Nat) :=
  2*(∑ j∈SingleLeaf.middle t,num j*(v j*v (t-j))) + num (t-1)*(v (t-1)*v 1)

def passes (n t W a b : Nat) : Bool :=
  let cap := policy (n+1) W a b
  let v := fun j => twiceUpper j (cap j).1
  decide ((15*(charge t (LeafExact.total n t) v) : Int)<2*(integerBounds cap 0 t 5).1)

def checkBands (ok : Nat → Nat → Bool) (W a : Nat) : List Nat → Bool
  | [] => decide (W<a)
  | b::rest => ok a b && checkBands ok W (b+1) rest

abbrev bands (n t W : Nat) := checkBands (passes n t W) W

private theorem some_band (ok : Nat → Nat → Bool) (W a m : Nat) (lo : a≤m) (hi : m≤W) (ends : List Nat)
    (done : checkBands ok W a ends=true) : ∃ l h,l≤m ∧ m≤h ∧ ok l h=true := by
  induction ends generalizing a with
  | nil => simp [checkBands] at done; omega
  | cons b rest ih =>
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp done
    by_cases yes : m≤b
    · exact ⟨a,b,lo,yes,now⟩
    · exact ih (b+1) (by omega) later

private theorem rational_budget (n t W a b : Nat) (done : passes n t W a b=true) :
    let cap := policy (n+1) W a b
    let v := fun j => twiceUpper j (cap j).1
    let cost := fun j => (v j : ℚ)/2
    2*(∑ j∈SingleLeaf.middle t,(LeafExact.total n t j : ℚ)*(cost j*cost (t-j))) +
      (LeafExact.total n t (t-1) : ℚ)*(cost (t-1)*cost 1)<4*((integerBounds cap 0 t 5).1 : ℚ)/120 := by
  let cap := policy (n+1) W a b
  let v := fun j => twiceUpper j (cap j).1
  let num := LeafExact.total n t
  have good : (15*(charge t num v) : Int)<2*(integerBounds cap 0 t 5).1 := of_decide_eq_true done
  have rat : (15 : ℚ)*(charge t num v)<2*((integerBounds cap 0 t 5).1 : ℚ) := by exact_mod_cast good
  have each (j) : (num j : ℚ)*((v j/2 : ℚ)*(v (t-j)/2 : ℚ))=
      ((num j*(v j*v (t-j)) : Nat) : ℚ)/4 := by push_cast; ring
  change 2*(∑ j∈SingleLeaf.middle t,(num j : ℚ)*(_*_)) + (num (t-1) : ℚ)*(_*_) < _
  rw [sum_congr rfl (fun j _ => each j)]
  simp only [div_eq_mul_inv,←sum_mul,←Nat.cast_sum] at *
  unfold charge at rat
  push_cast at rat
  have totalCast : ((∑ j∈SingleLeaf.middle t,num j*(v j*v (t-j)) : Nat) : ℚ)=
      ∑ j∈SingleLeaf.middle t,(num j : ℚ)*(v j*v (t-j)) := by push_cast; rfl
  rw [totalCast]
  change 2*(_*(4:ℚ)⁻¹)+(num (t-1) : ℚ)*(((v (t-1) : ℚ)*2⁻¹)*((v 1 : ℚ)*2⁻¹)) < 4*((integerBounds cap 0 t 5).1 : ℚ)*120⁻¹
  linarith only [rat]

local instance (priority := 2000) {n : Nat} : DecidableEq (Fin n) := (inferInstance : LinearOrder (Fin n)).toDecidableEq

theorem select_policy {n t W : Nat} (F : Factor (Fin (n+1)) (Fin n)) (B : Finset (Fin (n+1)))
    (r : Fin (n+1)) (rb : r∈B) (odd : n%2=1) (ws : Bᶜ.card=3*t) (few : n-3*t<3)
    (weight : W=labelHigh (n+1) (3*t)) (ok : Nat → Nat → Bool) (ends : List Nat)
    (checked : checkBands ok W ((W+2)/3) ends=true) :
    ∃ a b,a≤(sides F {r} Bᶜ 3).card ∧ (sides F {r} Bᶜ 3).card≤b ∧ ok a b=true ∧ ∀ q (U : Finset (Free B)),U.card=3*q →
      ((policy (n+1) W a b q).1≤(U.powersetCard 3∩ordinaryScopes F B r 1).card ∧
       (U.powersetCard 3∩ordinaryScopes F B r 1).card≤(policy (n+1) W a b q).2) := by
  let S := sides F {r} Bᶜ 3
  let m := S.card
  have nq : r∉Bᶜ := not_mem_compl.mpr rb
  have orderV : Fintype.card (Fin (n+1))=n+1 := Fintype.card_fin _
  have even : 2*((n+1)/2)=n+1 := by omega
  have Wq := (label_interval F r Bᶜ nq (n+1) orderV even).2.2 (by rw [ws]; omega)
  rw [ws,←weight] at Wq
  have per (T) (h : T∈S) := copies_range F r Bᶜ nq T h
  have one := sum_le_sum (fun T h => (per T h).1)
  have three := sum_le_sum (fun T h => (per T h).2)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at one three
  have sw : (∑ T∈S,copies F r T)=W := (sum_copies F r Bᶜ).symm.trans Wq
  rw [sw] at one three
  obtain ⟨a,b,am,mb,done⟩ := some_band ok W ((W+2)/3) m (by change _≤S.card; omega) one ends checked
  refine ⟨a,b,am,mb,done,?_⟩
  intro q U sz
  have actual := free_region F B r rb (n+1) orderV even U
  rw [Wq,sz] at actual
  have en := policy_bounds (n+1) W a b m q am mb
  exact ⟨en.1.trans actual.1,actual.2.trans en.2⟩

theorem prescribed {n t : Nat} (g : Coloring n n) (odd : n%2=1) (ht : 5≤t) (order : n=3*t+2)
    (B : Finset (Fin (n+1))) (rb : Fin.last n∈B) (bs : B.card=3) (ws : Bᶜ.card=3*t)
    (W : Nat) (weight : W=labelHigh (n+1) (3*t)) (ends : List Nat)
    (checked : bands n t W ((W+2)/3) ends=true) : Upper g (2*t+2) := by
  classical
  let r := Fin.last n
  let F := coloringFactor (augment odd g)
  let bad := ordinaryScopes F B r
  let H := bad 1
  obtain ⟨a,b,_,_,done,bound⟩ := select_policy F B r rb odd ws (by omega) weight (passes n t W) ends checked
  let cap := policy (n+1) W a b
  let v := fun j => twiceUpper j (cap j).1
  let cost := fun j => (v j : ℚ)/2
  have rain : Rainbow F B := fun c => by
    have h := ends_bound (F.invol c) B
    change (lowerEnds (F.f c) B).card≤1
    omega
  have total : Fintype.card (Free B)=3*t := (Fintype.card_coe Bᶜ).trans ws
  have low := five_lower H cap bound t univ (by simpa using total) ht
  let val := (integerBounds cap 0 t 5).1
  have mass : (val : ℚ)/120≤(avoiding H (univ : Finset (Free B)) : ℚ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℚ)<120),mul_comm]
    exact_mod_cast low
  obtain ⟨L,p,hp⟩ := LeafSieve.moment_host t (by omega) total bad (SingleLeaf.scope_size F B r) cost
    (LeafExact.total n t) (LeafExact.scope_total F B r rb bs ws rain) (fun j _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
    (fun j _ U sz => by
      have u := twice_upper H U j _ sz (bound j U sz).1 (probe_pair_degree F B r rb)
      change _≤(v j : ℚ)/2
      rw [le_div_iff₀ (by norm_num : (0:ℚ)<2),mul_comm]
      exact_mod_cast u) ((val : ℚ)/120) mass
    (by simpa only [mul_div_assoc] using rational_budget n t W a b done)
  exact LeafGraph.upper g odd B rb bs t ws L p hp

end WildSieve.LeafMomentBudget
