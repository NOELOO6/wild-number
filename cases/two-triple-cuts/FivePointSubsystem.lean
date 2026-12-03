import DrawingCheck
import Mathlib.Data.Fintype.Prod

namespace WildSieve.FivePointSubsystem
open Finset WildExact WildDeletion EdgeWalk WildCuts.OneExtra.CoreTest

abbrev V := Fin 51

/-- Two copies of the round-robin coloring on 26 points with cyclic cross
matchings. Vertex 51 is the first team's distinguished point. -/
private def index (x : Fin 52) : Nat :=
  if x.val < 25 then x.val else if x.val = 51 then 25 else 26 + x.val%26

def paint (x y : Fin 52) : V :=
  let a := min (index x) (index y)
  let b := max (index x) (index y)
  let u := a%26
  let v := b%26
  let c := if a/26 = b/26 then (if v=25 then u else 13*(u+v)%25)
           else 25+(v+26-u)%26
  Fin.ofNat' 51 c

def completion : Coloring 52 51 where
  paint := paint
  symm := by native_decide
  proper := by native_decide

def graph : Coloring 51 51 := restrict completion

theorem root_labels : ∀ x : V, paint (Fin.last 51) x.castSucc = x := by native_decide

def rooted : Finset (Finset V) :=
  ((univ : Finset (V × V)).filter fun e => e.1 < e.2).image
    fun e => {e.1,e.2,graph.paint e.1 e.2}

theorem distinct_triples : rooted.card = 1213 := by native_decide

def five : Finset V := {0,5,10,15,20}
def core : Finset V := insert 26 five

/-- Every triple drawn from the five ordinary points is invariant in some
color after restoring its root edge. -/
theorem trapped_triples : ∀ A : ↥(five.powersetCard 3),
    ∃ c : V, ∀ x y : V, x ≠ y → graph.paint x y = c → (x∈A.val ↔ y∈A.val) := by
  native_decide

theorem no_local_solution (A : Finset V) (ha : A ∈ core.powersetCard 3) (w : Lines 51)
    (within : ∀ e ∈ w, (e.1 ∉ core ∧ e.2 ∉ core) ∨
      (e.1 ∈ A ∧ e.2 ∈ A) ∨ (e.1 ∈ core \ A ∧ e.2 ∈ core \ A)) : ¬Works graph w := by
  have pick : ∀ s : ↥(core.powersetCard 3),
      ∃ H : ↥(five.powersetCard 3), H.val = s.val ∨ H.val = core \ s.val := by native_decide
  obtain ⟨H,eq⟩ := pick ⟨A,ha⟩
  obtain ⟨c,clr⟩ := trapped_triples H
  have subset : H.val ⊆ core := by
    have h := (mem_powersetCard.mp H.property).1
    exact h.trans (subset_insert _ _)
  have stable {u v : V} (e : (u,v)∈w) : u∈H.val ↔ v∈H.val := by
    rcases within _ e with out | h | h
    · exact iff_of_false (fun hu => out.1 (subset hu)) (fun hv => out.2 (subset hv))
    · rcases eq with e | e <;> rw [e]
      · exact iff_of_true h.1 h.2
      · exact iff_of_false (fun hu => (mem_sdiff.mp hu).2 h.1)
                           (fun hv => (mem_sdiff.mp hv).2 h.2)
    · rcases eq with e | e <;> rw [e]
      · exact iff_of_false (mem_sdiff.mp h.1).2 (mem_sdiff.mp h.2).2
      · exact iff_of_true h.1 h.2
  have stay {u v : V} (path : Walk (Joined graph w c) u v) : u∈H.val → v∈H.val := by
    induction path with
    | stay => exact id
    | step _ edge ih =>
      rcases edge with (e|e)|⟨ne,h⟩
      · exact fun hu => (stable e).mp (ih hu)
      · exact fun hu => (stable e).mpr (ih hu)
      · exact fun hu => (clr _ _ ne h).mp (ih hu)
  have witnesses : ∀ S : ↥(five.powersetCard 3), S.val.Nonempty ∧ (1:V)∉S.val := by native_decide
  obtain ⟨⟨x,hx⟩,h1⟩ := witnesses H
  exact fun wins => h1 (stay (wins c x 1) hx)

def fixedBlocks : List (List V) := [[25, 22, 19], [18, 48, 39], [7, 2, 1], [17, 4, 33], [34, 40, 50], [23, 43, 38], [31, 21, 28], [8, 13, 30], [29, 44, 41], [45, 16, 3], [32, 24, 12], [47, 46, 49], [27, 11, 35], [6, 37, 14], [36, 9, 42]]

private def tree : List V → List (Edge 51)
  | [] => []
  | x :: xs => xs.map fun y => (min x y,max x y)

def drawing (A B : List V) := ((A :: B :: fixedBlocks).flatMap tree)

private def choices : List (List V) := [[0, 5, 10], [0, 5, 15], [0, 5, 20], [0, 5, 26], [0, 10, 15], [0, 10, 20], [0, 10, 26], [0, 15, 20], [0, 15, 26], [0, 20, 26]]

private def failures (A : List V) : List Nat :=
  let B := ([0,5,10,15,20,26] : List V).filter fun x => decide (x ∉ A)
  ((List.finRange 51).filter fun c => !(passes 0 (drawing A B ++ colored graph c))).map Fin.val

/-- The initially failed color is 5. Every exchange fixes that color except
one, yet each of the ten subdivisions has at least one failed color. -/
theorem failed_colors : choices.map failures =
    [[5], [15], [0], [15], [0], [10,39], [5], [20], [20], [10]] := by native_decide

/-- The same starting layout with 0 and 22 exchanged across different triples. -/
def winner : List (Edge 51) :=
  (([[0,5,10],[15,20,26]] ++ fixedBlocks).map fun (block : List V) =>
    block.map fun x => if x = 0 then 22 else if x = 22 then 0 else x).flatMap tree

theorem exact_odd : Exact graph 34 :=
  WildCuts.OneExtra.CoreTest.winner graph (by decide) winner
    (by native_decide) (by native_decide) (by native_decide)

theorem exact_even : Exact completion 34 := by
  apply exact_of_upper _ (fun _ => even_lower (by decide) completion)
  apply upper_from_deletion
  obtain ⟨w,legal,size,works⟩ := exact_odd.1
  exact ⟨w,legal,size.le,works⟩

#print axioms failed_colors
#print axioms no_local_solution
#print axioms distinct_triples
#print axioms exact_odd
#print axioms exact_even
end WildSieve.FivePointSubsystem
