import Factors
import TwoFixedRigidity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace WildRingParity
open Finset
variable {m : Nat}

/-- Sum of a symmetric matrix with zero diagonal counts its upper triangle twice. -/
private theorem double_upper (H : Fin m → Fin m → Nat)
    (symm : ∀ i j, H i j = H j i) (diag : ∀ i, H i i = 0) :
    ∑ i, ∑ j, H i j = 2 * ∑ i, ∑ j, (if i<j then H i j else 0) := by
  let U := fun i j : Fin m => if i<j then H i j else 0
  have split (i j : Fin m) : H i j = U i j + U j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [U,h,not_lt.mpr h.le]
    · simp [U,diag]
    · simp [U,h,not_lt.mpr h.le,symm i j]
  change _ = 2 * ∑ i, ∑ j, U i j
  calc
    ∑ i, ∑ j, H i j = ∑ i, ∑ j, (U i j + U j i) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => split i j
    _ = (∑ i, ∑ j, U i j) + ∑ i, ∑ j, U j i := by simp only [sum_add_distrib]
    _ = _ := by rw [sum_comm (f := fun i j => U j i)]; omega

/-- Orienting exactly one edge between each two distinct rings gives a tournament. -/
private theorem twice_arcs (X : Fin m → Fin m → Nat) (diag : ∀ i, X i i = 0)
    (pair : ∀ i j, i ≠ j → X i j + X j i = 1) :
    2 * (∑ i, ∑ j, X i j) = m * (m-1) := by
  have entry (i j : Fin m) : X i j + X j i = if i=j then 0 else 1 := by
    by_cases e : i=j
    · subst j; simp [diag]
    · simpa [e] using pair i j e
  calc
    2 * (∑ i, ∑ j, X i j) = (∑ i, ∑ j, X i j) + ∑ i, ∑ j, X j i := by
      rw [sum_comm (f := fun i j => X j i)]; omega
    _ = ∑ i, ∑ j, (X i j+X j i) := by simp only [sum_add_distrib]
    _ = ∑ i : Fin m, ∑ j : Fin m, (if i=j then 0 else 1 : Nat) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => entry i j
    _ = m * (m-1) := by
      have row (i : Fin m) : (∑ j : Fin m, (if i=j then 0 else 1 : Nat)) = m-1 := by
        classical
        have calcRow := sum_erase_add (univ : Finset (Fin m)) (fun j => (if i=j then 0 else 1 : Nat)) (mem_univ i)
        dsimp only at calcRow
        rw [if_pos rfl,add_zero] at calcRow
        rw [←calcRow]
        calc
          _ = ∑ _j ∈ (univ.erase i), 1 := by
            apply sum_congr rfl; intro j hj
            simp [(ne_of_mem_erase hj).symm]
          _ = m-1 := by simp
      simp [row]

/-- Degree sum on one transversal of the rings. The residual edges are either
inside that transversal, mixed edges between rings, or sent to the second axis. -/
theorem axis_parity (H X : Fin m → Fin m → Nat) (axis : Fin m → Nat)
    (symm : ∀ i j, H i j=H j i) (loops : ∀ i, H i i=0) (sameRing : ∀ i, X i i=0)
    (opposite : ∀ i j, i≠j → X i j+X j i=1)
    (degree : ∀ i, (∑ j, H i j) + (∑ j, X i j) + axis i = m) :
    ∃ t, 2*(m*m) = 4*t + m*(m-1) + 2*∑ i, axis i := by
  have d : (∑ i, ((∑ j, H i j) + (∑ j, X i j) + axis i)) = ∑ _i : Fin m, m :=
    sum_congr rfl (fun i _ => degree i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  simp only [Nat.cast_id] at d
  rw [double_upper H symm loops] at d
  refine ⟨∑ i, ∑ j, (if i<j then H i j else 0),?_⟩
  have a := twice_arcs X sameRing opposite
  rw [←a,←d]
  ring

open WildSieve
abbrev V (m : Nat) := Bool ⊕ (Fin m × Bool)
abbrev C (m : Nat) := Option (Fin m × Bool)
abbrev Palette (m : Nat) := Factor (V m) (C m)
abbrev axis (b : Bool) : V m := Sum.inl b
abbrev pt (i : Fin m) (b : Bool) : V m := Sum.inr (i,b)
def flipV : V m → V m
  | .inl b => .inl b
  | .inr (i,b) => .inr (i,!b)
def flipC : C m → C m
  | none => none
  | some (i,b) => some (i,!b)
def weight : C m → Nat
  | some (_,false) => 1
  | _ => 0

noncomputable def adj (F : Palette m) (x y : V m) : Nat := by
  classical
  exact if ∃ i : Fin m, F.f (some (i,false)) x = y then 1 else 0

private theorem on_edge (F : Palette m) (x : V m) (c : C m) :
    adj F x (F.f c x) = weight c := by
  classical
  cases c with
  | none =>
    have hn : ¬∃ i, F.f (some (i,false)) x=F.f none x := by
      rintro ⟨i,h⟩; cases F.unique x h
    simp [adj,hn,weight]
  | some pair =>
    obtain ⟨i,b⟩ := pair
    cases b with
    | false => simp [adj,weight,show ∃ j, F.f (some (j,false)) x=F.f (some (i,false)) x from ⟨i,rfl⟩]
    | true =>
      have hn : ¬∃ j, F.f (some (j,false)) x=F.f (some (i,true)) x := by
        rintro ⟨j,h⟩; cases F.unique x h
      simp [adj,hn,weight]
private theorem adj_comm (F : Palette m) (x y : V m) : adj F x y=adj F y x := by
  classical
  have swap (x y : V m) (h : ∃ i, F.f (some (i,false)) x = y) :
      ∃ i, F.f (some (i,false)) y=x := by
    obtain ⟨i,rfl⟩ := h
    exact ⟨i,F.invol _ _⟩
  simp only [adj]
  simp only [show (∃ i, F.f (some (i,false)) x=y) ↔ (∃ i, F.f (some (i,false)) y=x) from
    ⟨swap x y,swap y x⟩]
private theorem total (F : Palette m) (x : V m) : ∑ y, adj F x y = m := by
  classical
  let N := (univ : Finset (Fin m)).image (fun i => F.f (some (i,false)) x)
  have mem (y : V m) : (∃ i, F.f (some (i,false)) x = y) ↔ y ∈ N := by simp [N]
  have inj : Function.Injective (fun i : Fin m => F.f (some (i,false)) x) := by
    intro i j h
    exact congrArg Prod.fst (Option.some.inj (F.unique x h))
  calc
    (∑ y, adj F x y) = ∑ y : V m, (if y ∈ N then 1 else 0 : Nat) := by
      exact sum_congr rfl (fun y _ => by simp only [adj, mem y])
    _ = N.card := by simp
    _ = m := by simp [N,card_image_of_injective _ inj]

/-- Choose the low end of each ring freely and select the colors meeting those
ends at the first fixed vertex. At K16 an even number of high ends receive
a selected color at the other fixed vertex. -/
theorem axis_count (F : Palette m)
    (respect : ∀ c x, F.f (flipC c) (flipV x) = flipV (F.f c x))
    (anchors : ∀ i, F.f (some (i,false)) (axis false)=pt i false)
    (rings : ∀ i, F.f none (pt i true)=pt i false) :
    ∃ t, 2*(m*m) = 4*t + m*(m-1) + 2*∑ i, adj F (pt i true) (axis true) := by
  classical
  apply axis_parity (fun i j => adj F (pt i true) (pt j true))
    (fun i j => adj F (pt i true) (pt j false))
  · exact fun i j => adj_comm _ _ _
  · intro i
    have hn : ¬∃ j, F.f (some (j,false)) (pt i true)=pt i true := by
      rintro ⟨j,h⟩; exact F.moving _ _ h.symm
    simp [adj,hn]
  · intro i
    simpa only [rings i,weight] using on_edge F (pt i true) none
  · intro i j ne
    obtain ⟨c,h⟩ := F.edge (pt i true) (pt j false) (by simp [pt])
    have other := (respect c (pt i true)).trans (congrArg flipV h)
    change F.f (flipC c) (pt i false) = pt j true at other
    have non : c ≠ none := by
      rintro rfl
      rw [rings] at h
      exact ne (congrArg Prod.fst (Sum.inr.inj h))
    have w : weight c + weight (flipC c)=1 := by
      obtain ⟨⟨k,b⟩,rfl⟩ := Option.ne_none_iff_exists'.mp non
      cases b <;> rfl
    calc
      _ = adj F (pt i true) (pt j false) + adj F (pt i false) (pt j true) := by rw [adj_comm F (pt j true) (pt i false)]
      _ = weight c + weight (flipC c) := congrArg₂ (·+·) (h ▸ on_edge F (pt i true) c) (other ▸ on_edge F (pt i false) (flipC c))
      _ = 1 := w
  · intro i
    have noAnchor : adj F (axis false) (pt i true) = 0 := by
      have hn : ¬∃ j, F.f (some (j,false)) (axis false) = pt i true := by simp [anchors,pt]
      simp [adj,hn]
    have h := total F (pt i true)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool, sum_add_distrib] at h
    rw [adj_comm F (pt i true) (axis false),noAnchor] at h
    dsimp only [pt,axis] at *
    omega

theorem even_second_axis (F : Palette 7)
    (respect : ∀ c x, F.f (flipC c) (flipV x) = flipV (F.f c x))
    (anchors : ∀ i, F.f (some (i,false)) (axis false)=pt i false)
    (rings : ∀ i, F.f none (pt i true)=pt i false) :
    Even (∑ i, adj F (pt i true) (axis true)) := by
  obtain ⟨t,h⟩ := axis_count F respect anchors rings
  exact ⟨14-t,by omega⟩

theorem aligned_divisibility (F : Palette m)
    (respect : ∀ c x, F.f (flipC c) (flipV x) = flipV (F.f c x))
    (anchors : ∀ i, F.f (some (i,false)) (axis false)=pt i false)
    (rings : ∀ i, F.f none (pt i true)=pt i false)
    (aligned : ∀ i, F.f (some (i,false)) (axis true)=pt i true) :
    4 ∣ m*(m-1) := by
  obtain ⟨t,h⟩ := axis_count F respect anchors rings
  have one (i : Fin m) : adj F (pt i true) (axis true)=1 := by
    rw [adj_comm,←aligned i,on_edge]; rfl
  simp only [one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  have e : m*m = m*(m-1)+m := by cases m with
    | zero => decide
    | succ n => simp only [Nat.succ_sub_one]; ring
  rw [e] at h
  exact ⟨t,by omega⟩

theorem seven_impossible (F : Palette 7)
    (respect : ∀ c x, F.f (flipC c) (flipV x) = flipV (F.f c x))
    (anchors : ∀ i, F.f (some (i,false)) (axis false)=pt i false)
    (rings : ∀ i, F.f none (pt i true)=pt i false) :
    ¬ (∀ i, F.f (some (i,false)) (axis true)=pt i true) := by
  intro aligned
  have bad := aligned_divisibility F respect anchors rings aligned
  norm_num at bad

#print axioms seven_impossible
end WildRingParity

namespace WildExact.FixedVertices
open Finset WildSieve
variable {n : Nat} {g : Coloring (n+1) n} {p : Equiv.Perm (Fin (n+1))} {q : Equiv.Perm (Fin n)}

/-- For a deletion at one fixed point, an invariant block containing the
other fixed point seals a cut in the fixed matching. -/
theorem invariant_axis_block {a b : Fin (n+1)} (ab : a≠b)
    (fixed : fixedSet p={a,b}) (act : respects g p q) (inv : Function.Involutive p)
    (T : Finset (Fin (n+1))) (hb : b∈T) (stable : ∀ x ∈ T, p x ∈ T) :
    Closed (mate g (g.paint a b)) (insert a T) := by
  have pa : p a=a := (mem_fixedSet p a).mp (by simp [fixed])
  have pb : p b=b := (mem_fixedSet p b).mp (by simp [fixed])
  have size : (fixedSet p).card=2 := by simp [fixed,ab]
  obtain ⟨c,one⟩ := one_fixed_color act size
  have cq : q (g.paint a b) = g.paint a b := by rw [←act a b ab,pa,pb]
  have same : g.paint a b=c := by
    have mem := (mem_fixedSet q _).mpr cq
    rwa [one,mem_singleton] at mem
  have ma : mate g c a=b := g.proper _ _ _ (mate_spec g c a).1 ab
    ((mate_spec g c a).2.trans same.symm)
  have mb : mate g c b=a := ma ▸ mate_involutive g c a
  rw [same]
  intro x hx
  rcases mem_insert.mp hx with rfl|ht
  · exact mem_insert_of_mem (ma ▸ hb)
  · by_cases xa : x=a
    · subst x; exact mem_insert_of_mem (ma ▸ hb)
    by_cases xb : x=b
    · subst x; exact mem_insert.mpr (.inl mb)
    have moving : p x≠x := by
      intro h
      have mem := (mem_fixedSet p x).mpr h
      simp [fixed,xa,xb] at mem
    exact mem_insert_of_mem ((moving_edge_of_one_color act inv one moving) ▸ stable x ht)

#print axioms invariant_axis_block
end WildExact.FixedVertices
