import StarDraw
import FrozenStats
import UniversalLower

namespace WildSixBlocks
open Finset WildExact WildSieve WildDeletion

local instance (priority := 2000) {m : Nat} : DecidableEq (Fin m) :=
  (inferInstance : LinearOrder (Fin m)).toDecidableEq
set_option maxHeartbeats 1200000

variable {n : Nat}

private theorem block_parity {V : Type} [DecidableEq V] (B : Fin 6 → Finset V)
    (apart : Pairwise fun i j => Disjoint (B i) (B j))
    (odd : ∀ i, (B i).card % 2 = 1) (I : Finset (Fin 6)) :
    (I.biUnion B).card % 2 = I.card % 2 := by
  rw [card_biUnion (fun i _ j _ h => apart h)]
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi,card_insert_of_not_mem hi,Nat.add_mod,odd,ih,Nat.add_comm 1,Nat.add_mod I.card 1]

/-- A nontrivial union of whole odd blocks closed by a perfect matching
on six blocks forces a closed union of two of the blocks. -/
theorem pair_obstruction {V : Type} [LinearOrder V] [Fintype V]
    (f : V → V) (inv : Function.Involutive f) (moving : ∀ v, v ≠ f v)
    (B : Fin 6 → Finset V) (apart : Pairwise fun i j => Disjoint (B i) (B j))
    (cover : univ.biUnion B = univ) (odd : ∀ i,(B i).card % 2 = 1)
    (safe : ∀ i j, i≠j → ¬ Closed f (B i ∪ B j))
    (S : Finset V) (yes : S.Nonempty) (no : ∃ y,y∉S) (closed : Closed f S)
    (whole : ∀ i, B i ⊆ S ∨ Disjoint (B i) S) : False := by
  classical
  obtain ⟨x,xs⟩ := yes
  obtain ⟨y,ys⟩ := no
  have closed' : Closed f Sᶜ := fun a ha => mem_compl.mpr (fun h =>
    mem_compl.mp ha (by simpa only [inv a] using closed _ h))
  let I : Finset (Fin 6) := univ.filter (fun i => B i ⊆ S)
  have index (i) : i ∈ I ↔ B i ⊆ S := by simp [I]
  have partition (a : V) : ∃ i, a ∈ B i := by
    have h : a ∈ univ.biUnion B := cover.symm ▸ mem_univ a
    simpa using h
  have side : I.biUnion B = S := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
      exact (index i).mp hi h
    · intro ha
      obtain ⟨i,hi⟩ := partition a
      exact mem_biUnion.mpr ⟨i,(index i).mpr ((whole i).resolve_right
        (fun d => disjoint_left.mp d hi ha)),hi⟩
  have other : Iᶜ.biUnion B = Sᶜ := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
      have d := (whole i).resolve_left (fun z => mem_compl.mp hi ((index i).mpr z))
      exact mem_compl.mpr (disjoint_left.mp d h)
    · intro ha
      obtain ⟨i,hi⟩ := partition a
      exact mem_biUnion.mpr ⟨i,mem_compl.mpr (fun h =>
        mem_compl.mp ha ((index i).mp h hi)),hi⟩
  have parity := block_parity B apart odd I
  rw [side,closed_size inv moving closed] at parity
  have nI : I.Nonempty := by
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp (side.symm ▸ xs)
    exact ⟨i,hi⟩
  have nJ : Iᶜ.Nonempty := by
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp (other.symm ▸ mem_compl.mpr ys)
    exact ⟨i,hi⟩
  have hI := card_pos.mpr nI
  have hJ := card_pos.mpr nJ
  have both := card_compl I
  rw [Fintype.card_fin] at both
  have two : I.card=2 ∨ Iᶜ.card=2 := by omega
  have exclude (J : Finset (Fin 6)) (sz : J.card=2) (cl : Closed f (J.biUnion B)) : False := by
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp sz
    exact safe i j ij (by simpa using cl)
  rcases two with a|b
  · exact exclude I a (side.symm ▸ closed)
  · exact exclude Iᶜ b (other.symm ▸ closed')

def blockLines (B : Fin 6 → Finset (Fin (n+1))) : Lines (n+1) :=
  univ.biUnion (fun i => spokes (B i))

theorem works_of_open_pairs (g : Coloring (n+1) n) (B : Fin 6 → Finset (Fin (n+1)))
    (apart : Pairwise fun i j => Disjoint (B i) (B j))
    (cover : univ.biUnion B = univ) (odd : ∀ i, (B i).card % 2 = 1)
    (safe : ∀ c i j, i ≠ j → ¬ Closed (mate g c) (B i ∪ B j)) :
    Works g (blockLines B) := by
  classical
  let w := blockLines B
  intro c x y
  apply Classical.byContradiction
  intro lost
  let S := univ.filter (fun v => Walk (Joined g w c) x v)
  have mem (v) : v ∈ S ↔ Walk (Joined g w c) x v := by simp [S]
  have xs : x ∈ S := (mem x).mpr (.stay x)
  have ys : y ∉ S := fun h => lost ((mem y).mp h)
  have closed : Closed (mate g c) S := fun a ha =>
    (mem _).mpr (.step ((mem a).mp ha) (Or.inr (mate_spec g c a)))
  have whole (i) : B i ⊆ S ∨ Disjoint (B i) S := by
    by_cases dis : Disjoint (B i) S
    · exact .inr dis
    obtain ⟨a,ai,aS⟩ := not_disjoint_iff.mp dis
    refine .inl (fun b bi => (mem b).mpr (((mem a).mp aS).join ?_))
    apply Walk.mapInto (E:=Touch w) id (fun _ _ h => .step (.stay _) (.inl h))
    exact in_star (fun e he => mem_biUnion.mpr ⟨i,mem_univ i,he⟩) ai bi
  exact pair_obstruction (mate g c) (mate_involutive g c) (fun v => (mate_spec g c v).1)
    B apart cover odd (safe c) S ⟨x,xs⟩ ⟨y,ys⟩ closed whole

/-- Six odd blocks in an even complete graph suffice if no color closes
any union of two blocks. The witnesses are ordinary edges drawn inside
the blocks, of total cost at most the number of vertices minus six. -/
theorem upper (g : Coloring (n+1) n) (B : Fin 6 → Finset (Fin (n+1)))
    (apart : Pairwise fun i j => Disjoint (B i) (B j))
    (cover : univ.biUnion B = univ) (odd : ∀ i, (B i).card % 2 = 1)
    (safe : ∀ c i j, i ≠ j → ¬ Closed (mate g c) (B i ∪ B j)) :
    Upper g ((n+1)-6) := by
  classical
  let w := univ.biUnion (fun i => spokes (B i))
  have pos (i) : 0 < (B i).card := by have := odd i; omega
  refine ⟨w,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,h⟩ := mem_biUnion.mp he
    exact spokes_legal (B i) e h
  · have h₁ : w.card ≤ ∑ i, ((B i).card-1) :=
      card_biUnion_le.trans (sum_le_sum (fun i _ => spokes_bound (B i)))
    have h₂ : ∑ i, ((B i).card-1+1) = ∑ i,(B i).card :=
      sum_congr rfl (fun i _ => by have := pos i; omega)
    have h₃ := card_biUnion (s:=univ) (t:=B) (fun i _ j _ h => apart h)
    rw [cover,card_univ,Fintype.card_fin] at h₃
    rw [sum_add_distrib] at h₂
    rw [show (∑ _i : Fin 6, (1:Nat)) = 6 by decide] at h₂
    omega
  exact works_of_open_pairs g B apart cover odd safe

theorem exact_sixteen (g : Coloring 16 15) (B : Fin 6 → Finset (Fin 16))
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) (cover : univ.biUnion B = univ)
    (odd : ∀ i, (B i).card % 2 = 1)
    (safe : ∀ c i j, i ≠ j → ¬ Closed (mate g c) (B i ∪ B j)) : Exact g 10 :=
  exact_of_upper (upper g B apart cover odd safe) (fun w h hw => even_lower (by decide) g h hw)

/-- Add the singleton root to a partition into five triples. -/
theorem with_singleton (f : Fin 15 → Fin 16 → Fin 16)
    (r : Fin 16) (T : Fin 5 → Finset (Fin 16)) (size : ∀ i,(T i).card = 3)
    (apart : Pairwise fun i j => Disjoint (T i) (T j)) (cover : univ.biUnion T = univ.erase r)
    (rootCuts : ∀ c i, ¬ Closed (f c) (insert r (T i)))
    (pairCuts : ∀ c i j, i≠j → ¬ Closed (f c) (T i ∪ T j)) :
    let B : Fin 6 → Finset (Fin 16) := Fin.cases {r} T
    (Pairwise fun i j => Disjoint (B i) (B j)) ∧ univ.biUnion B = univ ∧
    (∀ i,(B i).card % 2 = 1) ∧ (∀ c i j, i≠j → ¬ Closed (f c) (B i ∪ B j)) := by
  let B : Fin 6 → Finset (Fin 16) := Fin.cases {r} T
  have zero : B 0 = {r} := rfl
  have step (i : Fin 5) : B i.succ = T i := rfl
  have miss (i) : r ∉ T i := by
    intro hr
    have h : r ∈ univ.biUnion T := mem_biUnion.mpr ⟨i,mem_univ i,hr⟩
    rw [cover] at h
    exact (mem_erase.mp h).1 rfl
  change (Pairwise fun i j => Disjoint (B i) (B j)) ∧ univ.biUnion B = univ ∧
    (∀ i,(B i).card % 2 = 1) ∧ (∀ c i j, i≠j → ¬ Closed (f c) (B i ∪ B j))
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · intro _; simpa only [zero,step,disjoint_singleton_left] using miss _
    · intro _; simpa only [zero,step,disjoint_singleton_right] using miss _
    · intro ne; exact apart (fun h => ne (congrArg Fin.succ h))
  · ext v
    simp only [mem_univ,iff_true,mem_biUnion,true_and]
    by_cases vr : v=r
    · exact ⟨0,zero.symm ▸ mem_singleton.mpr vr⟩
    · have h : v ∈ univ.biUnion T := cover.symm ▸ mem_erase.mpr ⟨vr,mem_univ _⟩
      obtain ⟨i,_,ht⟩ := mem_biUnion.mp h
      exact ⟨i.succ,ht⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp [zero]
    | succ j => rw [step,size]
  · intro c i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · intro _; simpa [zero,step] using rootCuts c _
    · intro _; rw [step,zero,union_comm]; simpa using rootCuts c _
    · intro h; exact pairCuts c _ _ (fun eq => h (congrArg Fin.succ eq))

/-- The precise graph-level target for a K16 endgame certificate. There are
five singleton–triple cuts and ten triple–triple cuts. -/
theorem exact_five_triples (g : Coloring 16 15) (r : Fin 16) (T : Fin 5 → Finset (Fin 16))
    (size : ∀ i,(T i).card = 3) (apart : Pairwise fun i j => Disjoint (T i) (T j))
    (cover : univ.biUnion T = univ.erase r)
    (rootCuts : ∀ c i, ¬ Closed (mate g c) (insert r (T i)))
    (pairCuts : ∀ c i j, i≠j → ¬ Closed (mate g c) (T i ∪ T j)) : Exact g 10 := by
  let B : Fin 6 → Finset (Fin 16) := Fin.cases {r} T
  have h := with_singleton (mate g) r T size apart cover rootCuts pairCuts
  exact exact_sixteen g B h.1 h.2.1 h.2.2.1 h.2.2.2

#print axioms exact_five_triples
#print axioms exact_sixteen
end WildSixBlocks
