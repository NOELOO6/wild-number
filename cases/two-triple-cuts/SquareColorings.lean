import ManySquares
import MatchingModel

set_option maxRecDepth 16384

namespace WildNumber.SquareColorings
open Finset WildExact WildNumber.ManySquares
abbrev C := Fin 51
abbrev G := Coloring 52 51

noncomputable section

def edge (g : G) (c : C) (x : V) : Finset V := {x,mate g c x}
def edges (g : G) (c : C) : Sets := univ.image (edge g c)

theorem edge_size (g : G) (c : C) (x : V) : (edge g c x).card = 2 := by
  simp [edge,(mate_spec g c x).1]

theorem edge_eq_of_mem (g : G) (c : C) {x v : V} (h : x ∈ edge g c v) :
    edge g c x = edge g c v := by
  simp only [edge,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · rfl
  · simp [edge,mate_involutive g c v,Finset.pair_comm]

theorem in_edge (g : G) (c : C) (x : V) : x ∈ edge g c x := by simp [edge]

theorem edges_mem (g : G) (c : C) (x : V) : edge g c x ∈ edges g c :=
  mem_image.mpr ⟨x, mem_univ _, rfl⟩

theorem owner (g : G) (c : C) {x : V} {e : Finset V} (he : e ∈ edges g c)
    (hx : x ∈ e) : edge g c x = e := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp he
  exact edge_eq_of_mem g c hx

theorem exclusive (g : G) (c : C) {e f : Finset V} (he : e ∈ edges g c) (hf : f ∈ edges g c)
    (ne : e ≠ f) : Disjoint e f := by
  exact disjoint_left.mpr fun _ hx hy => ne ((owner g c he hx).symm.trans (owner g c hf hy))

theorem all_edge_sizes (g : G) (c : C) {e : Finset V} (h : e ∈ edges g c) : e.card=2 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact edge_size g c x

theorem edge_count (g : G) (c : C) : (edges g c).card=26 := by
  classical
  let es := edges g c
  have once (x : V) : ∑ e ∈ es, (if x ∈ e then 1 else 0 : Nat) = 1 := by
    rw [Finset.sum_eq_single (edge g c x)]
    · simp [in_edge]
    · intro e he ne
      exact if_neg (fun h => ne (owner g c he h).symm)
    · exact fun h => (h (edges_mem g c x)).elim
  have total := congrArg (fun f : V → Nat => ∑ x, f x) (funext once)
  change (∑ x : V, ∑ e ∈ es, if x ∈ e then 1 else 0) = ∑ _ : V, (1:Nat) at total
  rw [Finset.sum_comm] at total
  simp [sum_ite_mem] at total
  have ec : ∑ e ∈ es, e.card = es.card*2 := by
    calc ∑ e ∈ es, e.card = ∑ _ ∈ es, 2 := sum_congr rfl (fun e h => all_edge_sizes g c h)
         _ = _ := by simp
  change es.card = 26
  omega

def marked (g : G) (c : C) (r : V) : Sets :=
  ((edges g c).erase (edge g c r)).image (fun f => edge g c r ∪ f)

theorem marked_count (g : G) (c : C) (r : V) : (marked g c r).card=25 := by
  classical
  unfold marked
  rw [card_image_of_injOn,card_erase_of_mem (edges_mem g c r),edge_count]
  · intro e he f hf h
    have de := exclusive g c (mem_erase.mp he).2 (edges_mem g c r) (mem_erase.mp he).1
    have df := exclusive g c (mem_erase.mp hf).2 (edges_mem g c r) (mem_erase.mp hf).1
    have rem := congrArg (fun z => z \ edge g c r) h
    simpa [union_sdiff_distrib,sdiff_eq_self_of_disjoint de,sdiff_eq_self_of_disjoint df] using rem

def colorFours (g : G) (c : C) : Sets := univ.biUnion (marked g c)

theorem mark_size (g : G) (c : C) (r : V) {s : Finset V} (h : s ∈ marked g c r) : s.card=4 := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  have dis := (exclusive g c (mem_erase.mp hf).2 (edges_mem g c r) (mem_erase.mp hf).1).symm
  rw [card_union_of_disjoint dis,edge_size,all_edge_sizes g c (mem_erase.mp hf).2]

theorem through_iff (g : G) (c : C) (r : V) {s : Finset V} :
    s ∈ marked g c r ↔ s ∈ colorFours g c ∧ r ∈ s := by
  constructor
  · intro h
    refine ⟨mem_biUnion.mpr ⟨r,mem_univ _,h⟩,?_⟩
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (in_edge g c r)
  · rintro ⟨hs,hr⟩
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hs
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    rcases mem_union.mp hr with left | right
    · unfold marked
      rw [edge_eq_of_mem g c left]
      exact mem_image.mpr ⟨f,hf,rfl⟩
    · have own := owner g c (mem_erase.mp hf).2 right
      refine mem_image.mpr ⟨edge g c v,mem_erase.mpr ⟨?_,edges_mem g c v⟩,?_⟩
      · rw [own]
        exact (mem_erase.mp hf).1.symm
      · simp [own,union_comm]

def blocks (g : G) : Sets := univ.biUnion (colorFours g)
def colors (g : G) (s : Finset V) : Finset C := univ.filter (fun c => s ∈ colorFours g c)
def labels (g : G) (s : Finset V) := (colors g s).card

theorem four (g : G) (s : Finset V) (hs : s ∈ blocks g) : s.card=4 := by
  change s ∈ univ.biUnion (colorFours g) at hs
  obtain ⟨c,_,h⟩ := mem_biUnion.mp hs
  change s ∈ univ.biUnion (marked g c) at h
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp h
  exact mark_size g c r hr

theorem multiplicity (g : G) (s : Finset V) (hs : s ∈ blocks g) :
    1 ≤ labels g s ∧ labels g s ≤ 3 := by
  classical
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < s.card by rw [four g s hs]; decide)
  constructor
  · obtain ⟨c,_,hc⟩ := mem_biUnion.mp hs
    exact card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  · let image := (colors g s).image (fun c => mate g c r)
    have count : image.card = labels g s := card_image_of_injOn (by
      intro c _ d _ h
      exact ((mate_spec g c r).2.symm.trans (congrArg (g.paint r) h)).trans (mate_spec g d r).2)
    have inside : image ⊆ s.erase r := by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
      have fresh := (through_iff g c r).mpr ⟨(mem_filter.mp hc).2,hr⟩
      obtain ⟨f,_,eq⟩ := mem_image.mp fresh
      rw [← eq]
      exact mem_erase.mpr ⟨(mate_spec g c r).1.symm,mem_union_left _ (by simp [edge])⟩
    have bound := card_le_card inside
    rw [count,card_erase_of_mem hr,four g s hs] at bound
    exact bound

theorem total_labels (g : G) (r : V) : atVertex (blocks g) (labels g) r=1275 := by
  classical
  let value (s : Finset V) (c : C) : Nat := if s ∈ marked g c r then 1 else 0
  have one (s : Finset V) :
      (if r ∈ s then labels g s else 0) = ∑ c : C, value s c := by
    by_cases hr : r ∈ s
    · simp only [hr,if_true,labels,colors,Finset.card_filter]
      apply sum_congr rfl
      intro c _
      simp [value,through_iff,hr]
    · simp [hr,value,through_iff]
  have contained (c : C) : (blocks g).filter (fun s => s ∈ marked g c r) = marked g c r := by
    ext s
    simp only [mem_filter,and_iff_right_iff_imp]
    intro h
    exact mem_biUnion.mpr ⟨c, mem_univ _,((through_iff g c r).mp h).1⟩
  calc
    atVertex (blocks g) (labels g) r = ∑ s ∈ blocks g, ∑ c : C, value s c :=
      sum_congr rfl fun s _ => one s
    _ = ∑ c : C, ∑ s ∈ blocks g, value s c := Finset.sum_comm
    _ = ∑ _ : C, 25 := by
      apply sum_congr rfl
      intro c _
      simp only [value,← Finset.card_filter,contained,marked_count]
    _ = 1275 := by simp

/-- A square consists of two different color matchings on the same four-set. -/
def squareCount (g : G) : Nat := ∑ s ∈ blocks g, (labels g s).choose 2

theorem exists_deletion_of_many_squares (g : G) (h : 9725 ≤ squareCount g) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ 775 :=
  few_rooted_of_many_squares (blocks g) (four g) (labels g) (multiplicity g) (total_labels g) h

theorem exists_deletion_of_many_repetitions (g : G) (h : 6488 ≤ ∑ s ∈ blocks g, (labels g s-1)) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ 775 :=
  few_rooted_of_many_repetitions (blocks g) (four g) (labels g)
    (fun s hs => (multiplicity g s hs).1) (total_labels g) h

/-- A global alternating-square budget forcing a deletion at any supplied cutoff. -/
theorem deletion_of_square_budget (g : G) (k : Nat)
    (h : 52 * (3 * (1275 - (k+1)) / 2) < 4 * squareCount g) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ k := by
  by_contra noRoot
  have minimum (r : V) : k+1 ≤ atVertex (blocks g) (fun _ => 1) r := by
    exact Nat.lt_of_not_ge (fun hr => noRoot ⟨r,hr⟩)
  exact (not_lt_of_ge (square_cap_at_minimum _ (four g) _ (multiplicity g)
    (total_labels g) (k+1) minimum)) h

/-- Weight each four-set by its number of color labels beyond the first. -/
theorem deletion_of_repetition_budget (g : G) (k : Nat)
    (h : 52 * (1275 - (k+1)) < 4 * ∑ s ∈ blocks g, (labels g s - 1)) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ k := by
  by_contra noRoot
  have cap (r : V) : atVertex (blocks g) (fun s => labels g s - 1) r ≤ 1275-(k+1) := by
    have minRoot : k < atVertex (blocks g) (fun _ => 1) r := Nat.lt_of_not_ge (fun hr => noRoot ⟨r,hr⟩)
    have identity := rooted_excess_identity (blocks g) (labels g)
      (fun s hs => (multiplicity g s hs).1) r
    have load := total_labels g r
    omega
  have bound := sum_le_sum (s := (univ : Finset V)) (fun r _ => cap r)
  rw [count_four_times (blocks g) (four g)] at bound
  exact (not_lt_of_ge (by simpa using bound)) h

theorem deletion_850_of_squares (g : G) (h : 8269 ≤ squareCount g) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ 850 := by
  apply deletion_of_square_budget
  omega

theorem deletion_850_of_repetitions (g : G) (h : 5513 ≤ ∑ s ∈ blocks g, (labels g s - 1)) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ 850 := by
  apply deletion_of_repetition_budget
  omega

theorem deletion_975_of_squares (g : G) (h : 5825 ≤ squareCount g) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ 975 := by
  apply deletion_of_square_budget
  omega

theorem deletion_975_of_repetitions (g : G) (h : 3888 ≤ ∑ s ∈ blocks g, (labels g s - 1)) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ 975 := by
  apply deletion_of_repetition_budget
  omega

theorem deletion_1000_of_squares (g : G) (h : 5344 ≤ squareCount g) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ 1000 := by
  apply deletion_of_square_budget
  omega

theorem deletion_1000_of_repetitions (g : G) (h : 3563 ≤ ∑ s ∈ blocks g, (labels g s - 1)) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ 1000 := by
  apply deletion_of_repetition_budget
  omega

theorem deletion_1050_of_squares (g : G) (h : 4369 ≤ squareCount g) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ 1050 := by
  apply deletion_of_square_budget
  omega

theorem deletion_1050_of_repetitions (g : G) (h : 2913 ≤ ∑ s ∈ blocks g, (labels g s - 1)) :
    ∃ r, atVertex (blocks g) (fun _ => 1) r ≤ 1050 := by
  apply deletion_of_repetition_budget
  omega

#print axioms deletion_1050_of_squares
#print axioms deletion_1050_of_repetitions
#print axioms deletion_1000_of_squares
#print axioms deletion_1000_of_repetitions
#print axioms deletion_975_of_squares
#print axioms deletion_975_of_repetitions
#print axioms deletion_850_of_squares
#print axioms deletion_850_of_repetitions

#print axioms exists_deletion_of_many_squares
#print axioms exists_deletion_of_many_repetitions

end
end WildNumber.SquareColorings
