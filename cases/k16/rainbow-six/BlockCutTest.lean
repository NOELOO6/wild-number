import SixBlocks

namespace WildSixBlocks
open Finset WildExact WildSieve WildDeletion
variable {n : Nat}
private theorem spoke_ends {T : Finset (Fin n)} {e : Fin n × Fin n} (he : e ∈ spokes T) :
    e.1 ∈ T ∧ e.2 ∈ T := by
  unfold spokes at he
  split at he
  next h =>
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact ⟨min'_mem T h,(mem_erase.mp hv).2⟩
  next => simp at he

local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq

/-- Every working drawing confined to disjoint blocks crosses each
nontrivial cut of whole blocks in each color. The index type and the
block sizes are arbitrary. -/
theorem no_closed_blocks {I : Type} [DecidableEq I] (g : Coloring (n+1) n)
    (B : I → Finset (Fin (n+1))) (apart : Pairwise fun i j => Disjoint (B i) (B j))
    (nonempty : ∀ i,(B i).Nonempty) {w : Lines (n+1)}
    (within : ∀ e∈w, ∃ i, e.1∈B i ∧ e.2∈B i) (works : Works g w)
    (J : Finset I) (yes : J.Nonempty) (no : ∃ j,j∉J) (c : Fin n) :
    ¬ Closed (mate g c) (J.biUnion B) := by
  intro closed
  obtain ⟨i,hi⟩ := yes
  obtain ⟨j,hj⟩ := no
  obtain ⟨x,xb⟩ := nonempty i
  obtain ⟨y,yb⟩ := nonempty j
  have xs : x ∈ J.biUnion B := mem_biUnion.mpr ⟨i,hi,xb⟩
  have ys : y ∉ J.biUnion B := by
    intro hy
    obtain ⟨k,hk,yk⟩ := mem_biUnion.mp hy
    have neq : k ≠ j := fun eq => hj (eq ▸ hk)
    exact disjoint_left.mp (apart neq) yk yb
  have move {u v : Fin (n+1)} (atU : u ∈ J.biUnion B) (inside : ∃ k,u∈B k ∧ v∈B k) :
      v ∈ J.biUnion B := by
    obtain ⟨k,ku,kv⟩ := inside
    obtain ⟨i,inJ,iu⟩ := mem_biUnion.mp atU
    have eq : i=k := Classical.byContradiction (fun ne => disjoint_left.mp (apart ne) iu ku)
    exact mem_biUnion.mpr ⟨k,eq ▸ inJ,kv⟩
  have stay (z : Fin (n+1)) (path : Walk (Joined g w c) x z) : z ∈ J.biUnion B := by
    induction path with
    | stay => exact xs
    | @step a b _ edge ih =>
      rcases edge with (d|d)|⟨ne,col⟩
      · exact move ih (within _ d)
      · obtain ⟨k,bk,ak⟩ := within _ d
        exact move ih ⟨k,ak,bk⟩
      · have h := g.proper a (mate g c a) b (mate_spec g c a).1 ne ((mate_spec g c a).2.trans col.symm)
        exact h ▸ closed _ ih
  exact ys (stay y (works c x y))

/-- The fifteen possible pairs of blocks decide the chosen six-block
drawing in both directions. -/
theorem works_iff_open_pairs (g : Coloring (n+1) n) (B : Fin 6 → Finset (Fin (n+1)))
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) (cover : univ.biUnion B = univ)
    (odd : ∀ i, (B i).card % 2 = 1) :
    Works g (blockLines B) ↔ ∀ c i j, i ≠ j → ¬ Closed (mate g c) (B i ∪ B j) := by
  refine ⟨?_,works_of_open_pairs g B apart cover odd⟩
  intro works c i j _
  have within : ∀ e ∈ blockLines B, ∃ b, e.1 ∈ B b ∧ e.2 ∈ B b := by
    intro e he
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp he
    exact ⟨b,spoke_ends hb⟩
  have pos (b) : (B b).Nonempty := card_pos.mp (by have := odd b; omega)
  have out := (by decide : ∀ x y : Fin 6, ∃ z : Fin 6, z ∉ ({x,y} : Finset (Fin 6))) i j
  simpa using no_closed_blocks g B apart pos within works ({i,j} : Finset (Fin 6))
    (insert_nonempty i _) out c

#print axioms works_iff_open_pairs
#print axioms no_closed_blocks
end WildSixBlocks
