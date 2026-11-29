import SingleSieve
import TripleNeighbors
import LeafGraph

namespace WildSieve.SingleLeaf
open Finset
variable {n : Nat}
local notation "V" => Fin (n+1)
local notation "C" => Fin n
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq

def total (n t j : Nat) :=
  totalFor n (3*t) 2 0 (3*j) (3*t) + totalFor n (3*t) 2 1 (3*j) (3*t)
def degree (n t u : Nat) := min (Nat.fast_choose (u-1) 2) (shortDegree n 1 t u 1)

theorem scope_size (F : Factor V C) (B : Finset V) (r : V) (j : Nat) (X : Finset (Free B))
    (hit : X∈ordinaryScopes F B r j) : X.card=3*j := by
  obtain ⟨_,_,hd⟩ := (mem_gather _ _ _).mp hit
  exact (pull_mem.mp hd).1

theorem scope_count (F : Factor V C) (B : Finset V) (r : V) (hr : r∈B)
    (bs : B.card=2) (t : Nat) (ws : Bᶜ.card=3*t) (rain : Rainbow F B) (j : Nat) :
    (ordinaryScopes F B r j).card≤total n t j := by
  have b := bound_gather (fun D => pullSides F B D (3*j)) (ordinaryD r)
    (fun D => totalFor n Bᶜ.card B.card D.card (3*j) Bᶜ.card) (fun D hd => by
      have sub : D⊆B := by
        simp only [ordinaryD,List.mem_cons,List.not_mem_nil,or_false] at hd
        rcases hd with rfl|rfl
        · exact empty_subset _
        · exact singleton_subset_iff.mpr hr
      simpa only [Fintype.card_fin] using pull_total F B D (3*j) rain sub)
  simpa [ordinaryScopes,ordinaryD,total,bs,ws] using b

theorem scope_degree (F : Factor V C) (B : Finset V) (r : V) (hr : r∈B)
    (bs : B.card=2) (t : Nat) (ws : Bᶜ.card=3*t) (rain : Rainbow F B)
    (U : Finset (Free B)) (z : Free B) (hz : z∈U) :
    (active (ordinaryScopes F B r 1) U z).card≤degree n t U.card := by
  classical
  apply le_min
  · let A := active (ordinaryScopes F B r 1) U z
    have bound : A.card≤((U.erase z).powersetCard 2).card := by
      apply card_le_card_of_injOn (fun T => T.erase z)
      · intro T ht
        obtain ⟨hit,sub,zt⟩ := mem_filter.mp ht
        exact mem_powersetCard.mpr ⟨erase_subset_erase _ sub,by rw [card_erase_of_mem zt,scope_size _ _ _ _ _ hit]⟩
      · intro T ht X hx eq
        simpa only [insert_erase (mem_filter.mp ht).2.2,insert_erase (mem_filter.mp hx).2.2] using congrArg (insert z) eq
    simpa only [card_powersetCard,card_erase_of_mem hz,Nat.choose_eq_fast_choose] using bound
  · simpa only [Fintype.card_fin] using ordinary_degree F B r 1 t hr bs ws rain U z hz 1

private theorem map_diff (B : Finset V) (X Y : Finset (Free B)) :
    (X\Y).map (emb B)=X.map (emb B)\Y.map (emb B) := by
  simpa only [map_eq_image] using image_sdiff X Y (emb B).injective

private theorem complement_map (B : Finset V) (X : Finset (Free B)) :
    Xᶜ.map (emb B)=Bᶜ\X.map (emb B) := by
  classical
  have all : (univ : Finset (Free B)).map (emb B)=Bᶜ := by
    ext v
    exact ⟨fun h => map_free B _ h,fun h => mem_map.mpr ⟨⟨v,h⟩,mem_univ _,rfl⟩⟩
  rw [compl_eq_univ_sdiff,map_diff,all]

theorem last_mark (F : Factor V C) (B : Finset V) (r x : V) (rx : r≠x) (pair : B={r,x})
    (t : Nat) (even : t%2=0) (pos : 0<t) (ws : Bᶜ.card=3*t)
    (X : Finset (Free B)) (hit : X∈ordinaryScopes F B r (t-1)) : Xᶜ∈ordinaryScopes F B x 1 := by
  classical
  obtain ⟨D,allowed,hd⟩ := (mem_gather _ _ _).mp hit
  obtain ⟨sz,c,cl⟩ := pull_mem.mp hd
  have d : D={r} := by
    rcases (show D=∅ ∨ D={r} by simpa [ordinaryD] using allowed) with rfl|yes
    · rw [empty_union] at cl
      have eq := closed_size (F.invol c) (F.moving c) cl
      rw [card_map,sz] at eq
      omega
    · exact yes
  subst D
  have comp : ({r} ∪ X.map (emb B))ᶜ = {x} ∪ Xᶜ.map (emb B) := by
    rw [complement_map]
    have xn : x∉X.map (emb B) := fun h => mem_compl.mp (map_free B _ h) (by simp [pair])
    ext v
    by_cases vr : v=r
    · subst v; simp [pair,rx]
    by_cases vx : v=x
    · subst v; simp [pair,rx.symm,xn]
    · simp [pair,vr,vx]
  have rest := SixCounts.closed_complement F c _ cl
  rw [comp] at rest
  refine (mem_gather _ _ _).mpr ⟨{x},by simp [ordinaryD],pull_mem.mpr ⟨?_,c,rest⟩⟩
  rw [card_compl,Fintype.card_coe,ws,sz]
  omega

theorem six_through (F : Factor V C) (B : Finset V) (r : V) (hr : r∈B)
    (T : Finset (Free B)) (sz : T.card=3) :
    ((ordinaryScopes F B r 2).filter (T⊆·)).card≤n+3*((n+1)/2-3) := by
  classical
  let large := (ordinaryScopes F B r 2).filter (T⊆·)
  let A := T.map (emb B)
  have asize : A.card=3 := by simpa [A] using sz
  apply le_trans _ (SixCounts.degree_le F A asize)
  apply card_le_card_of_injOn (fun X => (X\T).map (emb B))
  · intro X hx
    obtain ⟨hit,sub⟩ := mem_filter.mp hx
    obtain ⟨D,allowed,hd⟩ := (mem_gather _ _ _).mp hit
    obtain ⟨size,c,cl⟩ := pull_mem.mp hd
    have closed : Closed (F.f c) (X.map (emb B)) := by
      rcases (show D=∅ ∨ D={r} by simpa [ordinaryD] using allowed) with rfl|rfl
      · simpa using cl
      · have no : r∉X.map (emb B) := fun h => mem_compl.mp (map_free B _ h) hr
        have count := closed_size (F.invol c) (F.moving c) cl
        rw [←insert_eq,card_insert_of_not_mem no,card_map,size] at count
        omega
    refine SixCounts.neigh_mem.mpr ⟨?_,?_,c,?_⟩
    · rw [map_diff]
      exact fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2
    · rw [card_map,card_sdiff sub,size,sz]
    · rw [show A=T.map (emb B) from rfl,←map_union,union_sdiff_of_subset sub]
      exact closed
  · intro X hx Y hy eq
    have e := map_injective (emb B) eq
    rw [←union_sdiff_of_subset (mem_filter.mp hx).2,←union_sdiff_of_subset (mem_filter.mp hy).2,e]

theorem marked_sixes (F : Factor V C) (B : Finset V) (r : V) (hr : r∈B)
    (K : Blocks (Free B)) (size : ∀ T∈K,T.card=3) :
    2*(∑ X∈ordinaryScopes F B r 2,(markedLayouts K X).card)≤K.card*(n+3*((n+1)/2-3)) := by
  classical
  let S := ordinaryScopes F B r 2
  rw [mul_sum]
  apply (sum_le_sum (fun X hx => two_blocks K X (scope_size F B r 2 X hx))).trans
  have swap : (∑ X∈S,(K.filter (·⊆X)).card) = ∑ T∈K,(S.filter (T⊆·)).card := by
    simp only [card_filter]
    rw [sum_comm]
  rw [swap]
  exact (sum_le_sum (fun T ht => six_through F B r hr T (size T ht))).trans_eq (by simp [nsmul_eq_mul])

end WildSieve.SingleLeaf
