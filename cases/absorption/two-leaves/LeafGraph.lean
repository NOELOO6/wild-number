import GraphSieve
import SplitLayout

namespace WildSieve.LeafGraph
open Finset WildExact WildDeletion
local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq

/-- Connect all marked ordinary vertices to a common free vertex. A
    disconnected side away from all three is a realized remote support. -/
theorem upper_of_size {n f : Nat} (g : Coloring n n) (odd : n%2=1) (B : Finset (Fin (n+1)))
    (rootIn : Fin.last n∈B) (bs : B.card=f+1) (t : Nat) (ws : Bᶜ.card=3*t)
    (L : Layout (univ : Finset (Free B))) (p : Free B)
    (host : ∀ j,0<j → j<t → ∀ X∈ordinaryScopes (coloringFactor (augment odd g)) B (Fin.last n) j,
      L∈sealEvent X → p∈X) : Upper g (2*t+f) := by
  classical
  let r := Fin.last n
  let F := coloringFactor (augment odd g)
  let fixed := B.erase r
  let core := insert p.val fixed
  let outside (T : Finset (Free B)) := spokes (oldPart (T.map (emb B)))
  let w := spokes (oldPart core) ∪ L.val.biUnion outside
  have pFree : p.val∉B := mem_compl.mp p.property
  have pr : p.val≠r := fun eq => pFree (eq ▸ rootIn)
  have nr : r∉core := by simp [core,fixed,Ne.symm pr]
  have coreSize : core.card=f+1 := by
    have pnot : p.val∉fixed := fun hp => pFree (mem_erase.mp hp).2
    rw [show core=insert p.val fixed from rfl,card_insert_of_not_mem pnot]
    simp [fixed,card_erase_of_mem rootIn,bs,r]
  have notroot (T : Finset (Free B)) : r∉T.map (emb B) := by
    intro h
    obtain ⟨a,_,eq⟩ := mem_map.mp h
    change a.val=r at eq
    exact (mem_compl.mp a.property) (eq ▸ rootIn)
  have num : L.val.card=t := by
    have v := L.property.1.card_vertices
    rw [L.property.2,card_univ,Fintype.card_coe,ws] at v
    omega
  refine ⟨w,?_,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with a|a
    · exact spokes_legal _ _ a
    · obtain ⟨T,_,h⟩ := mem_biUnion.mp a
      exact spokes_legal _ _ h
  · have inner := spokes_bound (oldPart core)
    rw [old_size _ nr,coreSize] at inner
    have outer : (L.val.biUnion outside).card≤2*t := by
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _∈L.val,2 := sum_le_sum fun T hT => by
          apply (spokes_bound _).trans
          rw [old_size _ (notroot T),card_map,L.property.1.size T hT]
        _ = _ := by simp [num,Nat.mul_comm]
    have z := card_union_le (spokes (oldPart core)) (L.val.biUnion outside)
    change (spokes (oldPart core) ∪ L.val.biUnion outside).card≤_
    omega
  intro c x y
  apply Classical.byContradiction
  intro lost
  obtain ⟨S,yes,no,closed,within⟩ := closed_side_of_failure g odd w c x y lost
  have big := within core nr subset_union_left
  have whole (T) (ht : T∈L.val) := within _ (notroot T) (fun e he => mem_union_right _ (mem_biUnion.mpr ⟨T,ht,he⟩))
  have against (Y : Finset (Fin (n+1))) (ny : Y.Nonempty) (cy : Closed (F.f c) Y)
      (py : p.val∉Y) (cyCore : Cohesive core Y) (wy : ∀ T∈L.val,Cohesive (T.map (emb B)) Y) : False := by
    let M := selected L Y
    let X := vertices M
    let j := M.card
    have sub : M⊆L.val := filter_subset _ _
    have part := L.property.1.sub sub
    have xm : X.card=3*j := part.card_vertices
    have missP : p∉X := fun h => py ((selected_mem L Y wy p).mp h)
    have dsub : Y∩B⊆{r} := by
      intro z hz
      obtain ⟨zy,zb⟩ := mem_inter.mp hz
      by_cases ze : z=r
      · exact mem_singleton.mpr ze
      · exact False.elim (py (cyCore z (mem_insert_of_mem (mem_erase.mpr ⟨ze,zb⟩)) p.val (mem_insert_self _ _) zy))
    have eq : Y∩B ∪ X.map (emb B)=Y := side_eq L Y wy
    have jpos : 0<j := by
      apply Nat.pos_of_ne_zero
      intro hj
      have zero : X.card=0 := by rw [xm,hj]
      have emp : X=∅ := card_eq_zero.mp zero
      have simple : Y∩B=Y := by simpa [emp] using eq
      have small : Y⊆{r} := simple ▸ dsub
      have split := closed_size (F.invol c) (F.moving c) cy
      have one := card_le_card small
      have pos := card_pos.mpr ny
      simp only [card_singleton] at one
      omega
    have jlt : j<t := by
      have le := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ X,fun eq => missP (eq ▸ mem_univ _)⟩)
      rw [card_univ,Fintype.card_coe,ws,xm] at le
      omega
    have choice : Y∩B ∈ ordinaryD r := by
      by_cases has : r∈Y∩B
      · have e : Y∩B={r} := Subset.antisymm dsub (singleton_subset_iff.mpr has)
        simp [ordinaryD,e]
      · have e : Y∩B=∅ := eq_empty_iff_forall_not_mem.mpr (fun z hz =>
          has ((mem_singleton.mp (dsub hz)) ▸ hz))
        simp [ordinaryD,e]
    have bad : X∈ordinaryScopes F B r j := (mem_gather _ _ _).mpr
      ⟨Y∩B,choice,pull_mem.mpr ⟨xm,c,by rwa [eq]⟩⟩
    exact missP (host j jpos jlt X bad (mem_seal.mpr ⟨⟨M,part,rfl⟩,sub⟩))
  change Closed (F.f c) S at closed
  by_cases ps : p.val∈S
  · have cc : Closed (F.f c) Sᶜ := fun v hv => mem_compl.mpr (fun fs => mem_compl.mp hv
      (by simpa [F.invol c v] using closed (F.f c v) fs))
    obtain ⟨v,hv⟩ := no
    exact against Sᶜ ⟨v,mem_compl.mpr hv⟩ cc (fun h => mem_compl.mp h ps) big.complement
      (fun T h => (whole T h).complement)
  · exact against S yes closed ps big whole

theorem upper {n : Nat} (g : Coloring n n) (odd : n%2=1) (B : Finset (Fin (n+1)))
    (rootIn : Fin.last n∈B) (bs : B.card=3) (t : Nat) (ws : Bᶜ.card=3*t)
    (L : Layout (univ : Finset (Free B))) (p : Free B)
    (host : ∀ j,0<j → j<t → ∀ X∈ordinaryScopes (coloringFactor (augment odd g)) B (Fin.last n) j,
      L∈sealEvent X → p∈X) : Upper g (2*t+2) :=
  upper_of_size g odd B rootIn bs t ws L p host

end WildSieve.LeafGraph
