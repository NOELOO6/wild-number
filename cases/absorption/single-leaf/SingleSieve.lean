import SingleHost

namespace WildSieve.SingleLeaf
open Finset
open LeafSieve (shortSide small)
variable {V : Type} [Fintype V] [DecidableEq V]

def partWeight (t j : Nat) : ℚ := (ways (t-j) : ℚ)/ways t

private def testScope (t : Nat) (bad : Nat → Blocks V) : Tests (Events (middle t) bad) → Finset V
  | .inl (i,false) => shortSide t i.1.val i.2.val
  | .inl (i,true) => i.2.val
  | .inr _ => univ

private noncomputable def testWeight (t : Nat) (bad : Nat → Blocks V) (K : Blocks V) :
    Tests (Events (middle t) bad) → ℚ
  | .inl (i,false) => sealWeight t (small t i.1.val)
  | .inl (i,true) => (markedLayouts K i.2.val).card * partWeight t i.1.val
  | .inr _ => (markedLayouts K (univ : Finset V)).card * partWeight t t

private theorem p_nonneg (t j : Nat) : 0≤partWeight t j := div_nonneg (by positivity) (by positivity)
private theorem w_nonneg (t j : Nat) : 0≤sealWeight t j :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem table_mass (t : Nat) (order : Fintype.card V=3*t) (bad : Nat → Blocks V) (K : Blocks V)
    (size : ∀ j,∀ X∈bad j,X.card=3*j)
    (count covered : Nat → Nat) (allMarked : Nat)
    (cnt : ∀ j∈middle t,(bad j).card≤count j)
    (inside : ∀ j∈middle t,(∑ X∈bad j,(markedLayouts K X).card)≤covered j)
    (full : (markedLayouts K (univ : Finset V)).card≤allMarked)
    (h : Nat → ℚ) (positive : ∀ u≤3*t,0<h u) :
    (∑ i,testWeight t bad K i*h (univ \ testScope t bad i).card) ≤
    (∑ j∈middle t, ((count j : ℚ)*(sealWeight t (small t j)*h (3*t-3*small t j)) +
      (covered j : ℚ)*(partWeight t j*h (3*t-3*j)))) +
      2*(allMarked : ℚ)*(partWeight t t*h 0) := by
  classical
  let Long := Events (middle t) bad
  let value (i : Tests Long) := testWeight t bad K i*h (univ \ testScope t bad i).card
  have val (i : Long) : value (.inl (i,false)) =
      sealWeight t (small t i.1.val)*h (3*t-3*small t i.1.val) := by
    dsimp only [value,testScope,testWeight]
    rw [card_sdiff (subset_univ _),card_univ,order,LeafSieve.short_size t _ order _ (size _ _ i.2.property)]
  have inn (i : Long) : value (.inl (i,true)) =
      (markedLayouts K i.2.val).card*(partWeight t i.1.val*h (3*t-3*i.1.val)) := by
    dsimp only [value,testScope,testWeight]
    rw [card_sdiff (subset_univ _),card_univ,order,size _ _ i.2.property,mul_assoc]
  have out (b : Bool) : value (.inr b) =
      (markedLayouts K (univ : Finset V)).card*(partWeight t t*h 0) := by
    simp [value,testScope,testWeight,mul_assoc]
  have mid : (∑ i : Long,(value (.inl (i, false))+value (.inl (i, true)))) ≤
      ∑ j∈middle t, ((count j : ℚ)*(sealWeight t (small t j)*h (3*t-3*small t j)) +
        (covered j : ℚ)*(partWeight t j*h (3*t-3*j))) := by
    rw [Fintype.sum_sigma,←sum_attach (middle t)]
    apply sum_le_sum
    intro j _
    simp only [val,inn,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,←sum_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt j.val j.property)
        (mul_nonneg (w_nonneg ..) (positive _ (Nat.sub_le _ _)).le)
    · apply mul_le_mul_of_nonneg_right _ (mul_nonneg (p_nonneg ..) (positive _ (Nat.sub_le _ _)).le)
      rw [←Nat.cast_sum]
      exact_mod_cast ((sum_attach (bad j.val) _).le.trans (inside j.val j.property))
  have excess := mul_le_mul_of_nonneg_right (by exact_mod_cast full :
      ((markedLayouts K (univ : Finset V)).card : ℚ)≤allMarked)
      (mul_nonneg (p_nonneg t t) (positive 0 (Nat.zero_le _)).le)
  change (∑ i,value i)≤_
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,out]
  rw [sum_congr rfl (fun i _ => add_comm (value (.inl (i,true))) (value (.inl (i,false))))]
  exact add_le_add mid (by linarith only [excess])

theorem certificate (t : Nat) (order : Fintype.card V=3*t) (bad : Nat → Blocks V) (K : Blocks V)
    (size : ∀ j,∀ X∈bad j,X.card=3*j)
    (last : ∀ X∈bad (t-1),Xᶜ∈K)
    (degree count covered : Nat → Nat) (allMarked : Nat)
    (loc : ∀ U z,z∈U → (active (bad 1) U z).card≤degree U.card)
    (cnt : ∀ j∈middle t,(bad j).card≤count j)
    (inside : ∀ j∈middle t,(∑ X∈bad j,(markedLayouts K X).card)≤covered j)
    (full : (markedLayouts K (univ : Finset V)).card≤allMarked)
    (h : Nat → ℚ) (positive : ∀ u≤3*t,0<h u)
    (budget : ∀ u,0<u → u≤3*t → (degree u : ℚ)*(sealWeight t 1*h (u-3))≤h (u-1)-h u)
    (tail : (∑ j∈middle t,((count j : ℚ)*(sealWeight t (small t j)*h (3*t-3*small t j)) +
      (covered j : ℚ)*(partWeight t j*h (3*t-3*j))))+2*(allMarked : ℚ)*(partWeight t t*h 0)<2*h (3*t)) :
    ∃ (L : Layout (univ : Finset V)) (p : V),∀ j,0<j → j<t → ∀ X∈bad j,L∈sealEvent X → p∈X := by
  classical
  letI : Nonempty (Layout (univ : Finset V)) := Fintype.card_pos_iff.mp
    ((card_layout _ _ (by simpa using order)).symm ▸ ways_pos t)
  let J : Finset Nat := {1}
  let s := @scope V J bad
  let cut := @scope V (middle t) bad
  have posU (U : Finset V) := positive U.card (order ▸ U.card_le_univ)
  have shortBound (U : Finset V) (z : V) (hz : z∈U) :
      (∑ i∈through s U z,sealWeight t i.1.val*h (U \ s i).card)≤h (U.erase z).card-h U.card := by
    rw [budget_sum J bad (fun j _ => size j),card_erase_of_mem hz]
    simp only [J,sum_singleton,Nat.mul_one]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast loc U z hz)
      (mul_nonneg (w_nonneg ..) (positive _ ((Nat.sub_le _ _).trans (order ▸ U.card_le_univ))).le)).trans
        (budget _ (card_pos.mpr ⟨z,hz⟩) (order ▸ U.card_le_univ))
  have cap := (table_mass t order bad K size count covered allMarked cnt inside full h positive).trans_lt tail
  obtain ⟨L,first,few⟩ := LeafSieve.below s (fun i => sealEvent (s i)) (fun i => sealWeight t i.1.val)
    (testScope t bad) (target cut K) (testWeight t bad K) 2
    (fun i => card_pos.mp (by
      change 0<i.2.val.card
      have hj : i.1.val=1 := mem_singleton.mp i.1.property
      rw [size _ _ i.2.property,hj]; decide))
    (fun _ => w_nonneg ..)
    (fun i => by
      rcases i with ⟨i,b⟩|b
      · cases b
        · exact w_nonneg ..
        · exact mul_nonneg (Nat.cast_nonneg _) (p_nonneg ..)
      · exact mul_nonneg (Nat.cast_nonneg _) (p_nonneg ..))
    (fun i => seal_lopsided t order s _ _ (size _ _ i.2.property))
    (fun i => by
      rcases i with ⟨i,b⟩|b
      · cases b
        · change Against s _ (shortSide t i.1.val i.2.val) (sealEvent i.2.val) _
          rw [←LeafSieve.short_event t i.1.val i.2.val]
          exact seal_lopsided t order s _ _ (LeafSieve.short_size t _ order _ (size _ _ i.2.property))
        · simpa [cut,testScope,testWeight,target,partWeight,div_eq_mul_inv,mul_assoc] using
            restricted_against t order s i.2.val i.1.val (size _ _ i.2.property) (markedLayouts K i.2.val)
      · simpa [testScope,testWeight,target,partWeight,div_eq_mul_inv,mul_assoc] using
          restricted_against t order s univ t (by simpa using order) (markedLayouts K univ))
    (fun U => h U.card) posU shortBound (by simpa [order] using cap)
  obtain ⟨p,hp⟩ := host_for_levels t order K bad size last L
    (fun X hx => first ⟨⟨1,by simp [J]⟩,X,hx⟩) (by change (LeafSieve.hits (target cut K) L).card≤1; omega)
  exact ⟨L,p,hp⟩

end WildSieve.SingleLeaf
