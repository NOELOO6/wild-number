import FreeRootTriples
import FilteredMarks

namespace WildSieve.SingleLeaf
open Finset SixCounts
variable {n : Nat}
local notation "V" => Fin (n+1)
local notation "C" => Fin n
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) := (inferInstance : LinearOrder (Fin m)).toDecidableEq

def markedDegree (n : Nat) := n-1+2*((n+1)/2-3)

private theorem absent_color (F : Factor V C) (c : C) (x : V) (A : Finset V) (asize : A.card=3)
    (closed : Closed (F.f c) ({x}∪A)) :
    Inside F c A=1 ∧ F.f c x∈A := by
  have outside : forcedOut F A c⊆{x} := by
    intro y hy
    obtain ⟨v,hv,eq⟩ := mem_image.mp (mem_sdiff.mp hy).1
    exact (mem_union.mp (eq ▸ closed v (mem_union_right _ hv))).resolve_right (mem_sdiff.mp hy).2
  have card := card_le_card outside
  rw [card_singleton,forced_size F A asize c] at card
  have ub := inside_le_one F A asize c
  have y := closed x (mem_union_left _ (mem_singleton_self _))
  exact ⟨by omega,(mem_union.mp y).resolve_left (fun h => F.moving c x (mem_singleton.mp h).symm)⟩

theorem marked_through (F : Factor V C) (B : Finset V) (r x : V) (hr : r∈B) (hx : x∈B)
    (T : Finset (Free B)) (tk : T∈ordinaryScopes F B x 1) :
    ((ordinaryScopes F B r 2).filter (T⊆·)).card≤markedDegree n := by
  classical
  let A := T.map (emb B)
  obtain ⟨sz,c0,cl⟩ := (RootLabelRegions.probe_iff F B x T).mp tk
  have asize : A.card=3 := by simpa [A] using sz
  obtain ⟨one,mate⟩ := absent_color F c0 x A asize cl
  let P := (univ : Finset C).erase c0
  let z := (n+1)/2-3
  let cost (c : C) := 1+z*Inside F c A
  have charge : (∑ c∈P,cost c)+cost c0= n+3*z := by
    rw [show (∑ c∈P,cost c)+cost c0=∑ c,cost c from sum_erase_add _ _ (mem_univ c0)]
    simp [cost,sum_add_distrib,←mul_sum,sum_inside,asize,Nat.mul_comm]
  have cn : cost c0=1+z := by simp [cost,one]
  have cover := (card_biUnion_le (s:=P) (t:=colorNeighbors F A)).trans
    (sum_le_sum (fun c _ => color_degree F A asize c))
  change (P.biUnion (colorNeighbors F A)).card≤∑ c∈P,cost c at cover
  apply le_trans _ (show (P.biUnion (colorNeighbors F A)).card≤markedDegree n by change _≤n-1+2*z; omega)
  apply card_le_card_of_injOn (fun X => (X\T).map (emb B))
  · intro X hit
    obtain ⟨scope,sub⟩ := mem_filter.mp hit
    obtain ⟨D,allow,hd⟩ := (mem_gather _ _ _).mp scope
    obtain ⟨size,c,closed⟩ := pull_mem.mp hd
    have clX : Closed (F.f c) (X.map (emb B)) := by
      rcases (show D=∅ ∨ D={r} by simpa [ordinaryD] using allow) with rfl|rfl
      · simpa using closed
      · have no : r∉X.map (emb B) := fun h => mem_compl.mp (map_free B _ h) hr
        have count := closed_size (F.invol c) (F.moving c) closed
        rw [←insert_eq,card_insert_of_not_mem no,card_map,size] at count
        omega
    have ne : c≠c0 := by
      rintro rfl
      have h := clX (F.f c x) (map_subset_map.mpr sub mate)
      rw [F.invol c x] at h
      exact mem_compl.mp (map_free B _ h) hx
    apply mem_biUnion.mpr
    refine ⟨c,mem_erase.mpr ⟨ne,mem_univ _⟩,candidate_mem.mpr ⟨?_,?_,?_⟩⟩
    · intro y hy
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
      apply mem_compl.mpr
      intro h
      obtain ⟨v,hv,eq⟩ := mem_map.mp h
      exact (mem_sdiff.mp hw).2 ((emb B).injective eq ▸ hv)
    · rw [card_map,card_sdiff sub,size,sz]
    · change Closed (F.f c) (T.map (emb B)∪(X\T).map (emb B))
      simpa only [←map_union,union_sdiff_of_subset sub] using clX
  · intro X xx Y yy eq
    have e := map_injective (emb B) eq
    rw [←union_sdiff_of_subset (mem_filter.mp xx).2,←union_sdiff_of_subset (mem_filter.mp yy).2,e]

def markedCovered (n t j : Nat) :=
  if j=2 then total n t 1*markedDegree n/2 else covered n t j

theorem markedCovered_bound (F : Factor V C) (B : Finset V) (r x : V) (rb : r∈B) (xb : x∈B)
    (bs : B.card=2) (t : Nat) (ws : Bᶜ.card=3*t) (rain : Rainbow F B) (j : Nat) :
    (∑ X∈ordinaryScopes F B r j,(markedLayouts (ordinaryScopes F B x 1) X).card)≤markedCovered n t j := by
  classical
  by_cases two : j=2
  · subst j
    let K := ordinaryScopes F B x 1
    let S := ordinaryScopes F B r 2
    rw [markedCovered,if_pos rfl,Nat.le_div_iff_mul_le (by decide : 0<2),Nat.mul_comm,mul_sum]
    apply (sum_le_sum (fun X h => two_blocks K X (scope_size F B r 2 X h))).trans
    have swap : (∑ X∈S,(K.filter (·⊆X)).card)=∑ T∈K,(S.filter (T⊆·)).card := by
      simp only [card_filter]; rw [sum_comm]
    rw [swap]
    apply (sum_le_sum (fun T h => marked_through F B r x rb xb T h)).trans
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (scope_count F B x xb bs t ws rain 1)
  · rw [markedCovered,if_neg two]
    exact covered_bound n t F B r x rb xb bs ws rain j

end WildSieve.SingleLeaf
