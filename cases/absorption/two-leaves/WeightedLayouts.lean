import WeightedHost
import ThinnedMoments

namespace WildSieve.LeafSieve
open Finset PartitionMoments
variable {V : Type} [Fintype V] [DecidableEq V]

theorem seal_card (H : Blocks V) (X : Finset V) :
    (FilteredCuts.layouts H ∅ univ ∩ sealEvent X).card=avoiding H X*avoiding H Xᶜ := by
  have eq := FilteredCuts.insert_cut H ∅ (univ : Finset V) X
  rw [univ_inter] at eq
  change (FilteredCuts.layouts H ∅ univ ∩ localSeal univ X).card=_
  rw [←eq,FilteredCuts.count_insert,univ_inter,←compl_eq_univ_sdiff,MomentBounds.avoiding_card,MomentBounds.avoiding_card]

theorem sum_price (H : Blocks V) (t : Nat) (order : Fintype.card V=3*t)
    (bad : Nat → Blocks V) (size : ∀ j,∀ X∈bad j,X.card=3*j)
    (cost : Nat → ℚ) (num : Nat → Nat) (J : Finset Nat) (small : ∀ j∈J,j≤t)
    (upper : ∀ j≤t,∀ U : Finset V,U.card=3*j → (avoiding H U : ℚ)≤cost j)
    (count : ∀ j,(bad j).card≤num j) (nn : ∀ j≤t,0≤cost j) :
    (∑ i : Events J bad,((FilteredCuts.layouts H ∅ univ ∩ sealEvent (scope i)).card : ℚ)) ≤
      ∑ j∈J,(num j : ℚ)*(cost j*cost (t-j)) := by
  classical
  rw [Fintype.sum_sigma,←sum_attach J]
  apply sum_le_sum
  intro j _
  have price (X : ↥(bad j.val)) : ((FilteredCuts.layouts H ∅ univ∩sealEvent X.val).card : ℚ)≤cost j.val*cost (t-j.val) := by
    have sz := size _ _ X.property
    have jt := small j.val j.property
    have bc : X.valᶜ.card=3*(t-j.val) := by rw [card_compl,order,sz]; omega
    rw [seal_card,Nat.cast_mul]
    exact mul_le_mul (upper j.val jt X.val sz) (upper (t-j.val) (Nat.sub_le ..) X.valᶜ bc)
      (Nat.cast_nonneg _) (nn j.val jt)
  have sum := sum_le_sum (s:=univ) (fun X _ => price X)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at sum
  exact sum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count j.val)
    (mul_nonneg (nn j.val (small j.val j.property)) (nn _ (Nat.sub_le ..))))

theorem host_from_counts (t : Nat) (ht : 4≤t) (order : Fintype.card V=3*t)
    (bad : Nat → Blocks V) (size : ∀ j,∀ X∈bad j,X.card=3*j)
    (bill : let A := FilteredCuts.layouts (bad 1) ∅ (univ : Finset V)
      2*(∑ i : Events (SingleLeaf.middle t) bad,(A∩sealEvent (scope i)).card)+
        (∑ i : Events {t-1} bad,(A∩sealEvent (scope i)).card)<4*A.card) :
    ∃ (L : Layout (univ : Finset V)) (p : V),∀ j,0<j → j<t → ∀ X∈bad j,L∈sealEvent X → p∈X := by
  classical
  let A := FilteredCuts.layouts (bad 1) ∅ (univ : Finset V)
  let M := SingleLeaf.middle t
  let J : Finset Nat := {t-1}
  let e (i : Events M bad) := sealEvent (scope i)
  let f (i : Events J bad) := sealEvent (scope i)
  have ms (j) (hj : j∈M) := mem_filter.mp hj
  obtain ⟨L,hl,few⟩ := below_on A e f bill
  obtain ⟨p,pm,pl⟩ := weighted_host t ht order (@scope V M bad) (@scope V J bad) (hits e L) (hits f L)
    (fun i _ => by rw [scope,size _ _ i.2.property]; have := (ms _ i.1.property).2; omega)
    (fun i _ => by rw [card_compl,order,scope,size _ _ i.2.property,show i.1.val=t-1 from mem_singleton.mp i.1.property]; omega) few
  refine ⟨L,p,?_⟩
  intro j pos lt X hx hit
  by_cases one : j=1
  · subst j
    have block := SingleLeaf.block_of_one L X (size 1 X hx) hit
    exact False.elim ((FilteredCuts.mem_layouts.mp hl X block).1 hx)
  by_cases last : j=t-1
  · let i : Events J bad := ⟨⟨j,mem_singleton.mpr last⟩,X,hx⟩
    exact pl i (mem_filter.mpr ⟨mem_univ _,hit⟩)
  · let i : Events M bad := ⟨⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩⟩,X,hx⟩
    exact pm i (mem_filter.mpr ⟨mem_univ _,hit⟩)

theorem moment_host (t : Nat) (ht : 4≤t) (order : Fintype.card V=3*t)
    (bad : Nat → Blocks V) (size : ∀ j,∀ X∈bad j,X.card=3*j)
    (cost : Nat → ℚ) (num : Nat → Nat) (count : ∀ j,(bad j).card≤num j) (nn : ∀ j≤t,0≤cost j)
    (upper : ∀ j≤t,∀ U : Finset V,U.card=3*j → (avoiding (bad 1) U : ℚ)≤cost j)
    (low : ℚ) (lower : low≤(avoiding (bad 1) (univ : Finset V) : ℚ))
    (budget : 2*(∑ j∈SingleLeaf.middle t,(num j : ℚ)*(cost j*cost (t-j))) +
      (num (t-1) : ℚ)*(cost (t-1)*cost 1)<4*low) :
    ∃ (L : Layout (univ : Finset V)) (p : V),∀ j,0<j → j<t → ∀ X∈bad j,L∈sealEvent X → p∈X := by
  classical
  let A := FilteredCuts.layouts (bad 1) ∅ (univ : Finset V)
  let M := SingleLeaf.middle t
  let J : Finset Nat := {t-1}
  let e (i : Events M bad) := sealEvent (scope i)
  let f (i : Events J bad) := sealEvent (scope i)
  have ms (j) (hj : j∈M) := mem_filter.mp hj
  have mid := sum_price (bad 1) t order bad size cost num M (fun j hj => by have := mem_range.mp (ms j hj).1; omega) upper count nn
  have late := sum_price (bad 1) t order bad size cost num J (fun j hj => by have := mem_singleton.mp hj; omega) upper count nn
  rw [show J={t-1} from rfl,sum_singleton,show t-(t-1)=1 by omega] at late
  rw [MomentBounds.avoiding_card] at lower
  have bill : 2*(∑ i,(A∩e i).card)+(∑ i,(A∩f i).card)<4*A.card := by
    have real : 2*(∑ i,((A∩e i).card : ℚ))+(∑ i,((A∩f i).card : ℚ))<4*(A.card : ℚ) :=
      ((add_le_add (mul_le_mul_of_nonneg_left mid (by norm_num : (0:ℚ)≤2)) late).trans_lt budget).trans_le
        (mul_le_mul_of_nonneg_left lower (by norm_num))
    exact_mod_cast real
  exact host_from_counts t ht order bad size bill

end WildSieve.LeafSieve
