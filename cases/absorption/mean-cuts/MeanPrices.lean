import MeanSides
import FourthMoment
import LeafMomentBudget

namespace WildSieve.MeanSides
open Finset PairSample LeafSieve MomentBounds PartitionMoments
variable {n : Nat}
local notation "V" => Fin (n+1)
local notation "C" => Fin n
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) := (inferInstance : LinearOrder (Fin m)).toDecidableEq

def price (upper : Nat → Nat → Nat) (q lo hi : Nat) : Price :=
  let top := upper q lo
  let s := top-upper q hi
  let d := max 1 (hi-lo)
  ⟨top,(range (hi+1-lo)).sup (fun k => d*upper q (lo+k)+s*(lo+k)),s,d⟩

theorem inside_price (upper : Nat → Nat → Nat) (q lo hi v : Nat) (l : lo≤v) (h : v≤hi) :
    let p := price upper q lo hi
    p.denominator*upper q v + p.slope*v≤p.intercept := by
  have hit : v-lo∈range (hi+1-lo) := mem_range.mpr (by omega)
  have eq : lo+(v-lo)=v := by omega
  exact (eq ▸ Finset.le_sup (f:=fun k => max 1 (hi-lo)*upper q (lo+k) +
    (upper q lo-upper q hi)*(lo+k)) hit)

def levelPriceWith (upper : Nat → Nat → Nat) (n t W a b j : Nat) :=
  let k := small t j
  let cap := LeafMomentBudget.policy (n+1) W a b
  let p := price upper (t-k) (cap (t-k)).1 (cap (t-k)).2
  let frozenCount := n+1-3*t
  upper k (cap k).1*totalPrice p n (3*t) frozenCount (frozenSize frozenCount t j) (3*k) a

theorem level_bound_with (upper : Nat → Nat → Nat) (F : Factor V C) (B : Finset V) (r : V) (rb : r∈B) (rain : Rainbow F B)
    (t W a b : Nat) (ws : Bᶜ.card=3*t) (am : a≤(sides F {r} Bᶜ 3).card)
    (bound : ∀ q (U : Finset (Free B)), U.card=3*q →
      (LeafMomentBudget.policy (n+1) W a b q).1≤(U.powersetCard 3∩ordinaryScopes F B r 1).card ∧
      (U.powersetCard 3∩ordinaryScopes F B r 1).card≤(LeafMomentBudget.policy (n+1) W a b q).2)
    (valid : ∀ q (U : Finset (Free B)),U.card=3*q → ∀ a≤(U.powersetCard 3∩ordinaryScopes F B r 1).card,
      24*avoiding (ordinaryScopes F B r 1) U≤upper q a)
    (j : Nat) (jt : j≤t) :
    let bad := ordinaryScopes F B r
    let A := FilteredCuts.layouts (bad 1) ∅ (univ : Finset (Free B))
    576*(∑ X∈bad j,(A∩sealEvent X).card)≤levelPriceWith upper n t W a b j := by
  classical
  let bad := ordinaryScopes F B r
  let H := bad 1
  let A := FilteredCuts.layouts H ∅ (univ : Finset (Free B))
  let k := small t j
  let cap := LeafMomentBudget.policy (n+1) W a b
  let p := price upper (t-k) (cap (t-k)).1 (cap (t-k)).2
  let D := frozen B r t j
  let K := sides F {r} Bᶜ 3
  let fn (X : Finset (Free B)) := (shortSide t j X).map (emb B)
  let cost (Y : Finset V) := 24*avoiding H (exterior B Y)
  let smallCap := upper k (cap k).1
  have total : Fintype.card (Free B)=3*t := (Fintype.card_coe Bᶜ).trans ws
  have kn : k≤t := (min_le_left ..).trans jt
  have law (Y : Finset V) (yq : Y⊆Bᶜ) (ys : Y.card=3*k) : cost Y≤p.top ∧
      p.denominator*cost Y+p.slope*(remaining K Y).card≤p.intercept := by
    let U := exterior B Y
    have us : U.card=3*(t-k) := by
      have eq := congrArg Finset.card (exterior_map B Y)
      rw [card_map,card_sdiff yq,ws,ys] at eq
      dsimp only [U]; omega
    have inc := bound (t-k) U us
    have pcap := valid (t-k) U us _ inc.1
    have actual := valid (t-k) U us _ (Nat.le_refl _)
    have line := inside_price upper (t-k) _ _ _ inc.1 inc.2
    have mc := exterior_count F B r Y
    change (U.powersetCard 3∩H).card=(remaining K Y).card at mc
    refine ⟨pcap,?_⟩
    rw [←mc]; exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ actual) _).trans line
  have incl : D⊆B := by unfold D frozen; split_ifs; exacts [root_sub B r rb _,sdiff_subset]
  have sub : K⊆Bᶜ.powersetCard 3 := by
    intro T ht
    obtain ⟨c,h⟩ := side_mem.mp ht
    exact mem_powersetCard.mpr ⟨(candidate_mem.mp h).1,(candidate_mem.mp h).2.1⟩
  have all := all_colors F B D incl rain K sub (RootLabelRegions.rooted_pair_degree F r Bᶜ (not_mem_compl.mpr rb))
    a am (3*k) p (by change 0<max 1 _; omega) cost law
  have row (X) (h : X∈bad j) : 576*(A∩sealEvent X).card≤smallCap*cost (fn X) := by
    let Y := shortSide t j X
    have sz := short_size t j total X (SingleLeaf.scope_size F B r j X h)
    have hi := valid k Y sz _ (bound k Y sz).1
    have event : sealEvent X=sealEvent Y := (short_event t j X).symm
    rw [event,seal_card]
    change 576*(avoiding H Y*avoiding H Yᶜ)≤smallCap*(24*avoiding H (exterior B (Y.map (emb B))))
    rw [ext_of_map]
    calc
      _ = (24*avoiding H Y)*(24*avoiding H Yᶜ) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  have inj : Function.Injective fn := by
    intro X Y eq
    have e := map_injective (emb B) eq
    change shortSide t j X=shortSide t j Y at e
    unfold shortSide at e; split_ifs at e
    · exact e
    · exact compl_injective e
  have spec : (bad j).image fn⊆sides F D Bᶜ (3*k) := by
    intro Y h; obtain ⟨X,hx,rfl⟩ := mem_image.mp h
    exact short_mem F B r rb t j ws X hx
  have sm := sum_le_sum row
  rw [←mul_sum,←mul_sum,←sum_image inj.injOn] at sm
  have cards : B.card=n+1-3*t := by have eq := card_compl_add_card B; rw [Fintype.card_fin,ws] at eq; omega
  rw [frozen_size B r rb,ws,cards,Fintype.card_fin] at all
  exact sm.trans (Nat.mul_le_mul_left smallCap ((sum_le_sum_of_subset_of_nonneg spec (by simp)).trans all))

abbrev levelPrice := levelPriceWith fourthUpper

theorem level_bound (F : Factor V C) (B : Finset V) (r : V) (rb : r∈B) (rain : Rainbow F B)
    (t W a b : Nat) (ws : Bᶜ.card=3*t) (am : a≤(sides F {r} Bᶜ 3).card)
    (bound : ∀ q (U : Finset (Free B)), U.card=3*q →
      (LeafMomentBudget.policy (n+1) W a b q).1≤(U.powersetCard 3∩ordinaryScopes F B r 1).card ∧
      (U.powersetCard 3∩ordinaryScopes F B r 1).card≤(LeafMomentBudget.policy (n+1) W a b q).2)
    (j : Nat) (jt : j≤t) :
    let bad := ordinaryScopes F B r
    let A := FilteredCuts.layouts (bad 1) ∅ (univ : Finset (Free B))
    576*(∑ X∈bad j,(A∩sealEvent X).card)≤levelPrice n t W a b j :=
  level_bound_with fourthUpper F B r rb rain t W a b ws am bound
    (fun q U sz a avail => fourth_upper _ U q a sz avail (RootLabelRegions.probe_pair_degree F B r rb)) j jt

end WildSieve.MeanSides
