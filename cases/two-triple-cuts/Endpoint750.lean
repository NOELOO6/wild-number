import UniversalLower
import Mathlib.Data.Fintype.Prod

namespace WildSieve.Endpoint750
open Finset WildExact WildDeletion
abbrev V := Fin 51

/-- Third-point offsets for the four cyclic starters of the Steiner system on 25 points. -/
def offsets : Array Nat := #[0,3,24,1,11,13,15,21,20,19,16,4,17,5,18,6,10,12,14,9,8,7,23,22,2]

def entry (x y : V) : V := Id.run do
  let a := min x.val y.val
  let b := max x.val y.val
  let k := if a == b then a
    else if b < 25 then (a + offsets[(b-a)%25]!)%25
    else if a < 25 then
      if b == 50 then 25+a else if b == 25+a then 50 else 25+(2*a+50-b)%25
    else
      let t := if b == 50 then a-25 else (13*(a+b-50))%25
      (t+1)%25
  return Fin.ofNat' 51 k

def coloring : Coloring 51 51 where
  paint := entry
  symm := by native_decide
  proper := by native_decide

theorem misses_own_vertex : ∀ x y : V, x ≠ y → entry x y ≠ x := by native_decide

def rooted : Finset (Finset V) :=
  ((univ : Finset (V × V)).filter (fun e => e.1 < e.2)).image
    (fun e => {e.1,e.2,entry e.1 e.2})

theorem rooted_count : rooted.card = 750 := by native_decide

def wild : Lines 51 := ([(0,3),(0,11),(1,9),(1,39),(2,18),(2,24),(4,14),(4,50),
  (5,6),(5,35),(7,37),(7,44),(8,16),(8,41),(10,28),(10,48),(12,19),(12,25),
  (13,34),(13,36),(15,31),(15,33),(17,22),(17,27),(20,30),(20,46),
  (21,29),(21,43),(23,40),(23,42),(26,32),(26,45),(38,47),(38,49)]
  : List (V × V)).toFinset

instance (c x y : V) : Decidable (Joined coloring wild c x y) := by
  unfold Joined Touch
  infer_instance

def adjacent (c v : V) := (univ : Finset V).filter (fun w => Joined coloring wild c v w)

def balls (c : V) : ℕ → Finset V
  | 0 => {0}
  | i+1 => let old := balls c i; old ∪ old.biUnion (adjacent c)

theorem paths (c : V) (r : ℕ) {v : V} (mem : v ∈ balls c r) :
    Walk (Joined coloring wild c) 0 v := by
  induction r generalizing v with
  | zero => have eq : v = 0 := Finset.mem_singleton.mp mem; subst v; exact .stay _
  | succ r ih =>
    rcases Finset.mem_union.mp mem with old | fresh
    · exact ih old
    · obtain ⟨u, prev, edge⟩ := Finset.mem_biUnion.mp fresh
      exact .step (ih prev) (Finset.mem_filter.mp edge).2

theorem all_balls : ∀ c : V, balls c 19 = univ := by native_decide

theorem exactly_34 : Exact coloring 34 := by
  refine ⟨⟨wild, ?_, ?_, ?_⟩, fun w hw h => odd_lower (by decide) coloring hw h⟩
  · change ∀ e ∈ wild, e.1 < e.2; native_decide
  · native_decide
  · intro c x y
    have reach (v : V) := paths c 19 (v := v) (by rw [all_balls]; exact mem_univ v)
    exact (backwards (joined_symm coloring) (reach x)).join (reach y)

/-- Restore the omitted matching edges at vertex 51. -/
def completedEntry (x y : Fin 52) : V :=
  if x.val = 51 then Fin.ofNat' 51 y.val
  else if y.val = 51 then Fin.ofNat' 51 x.val
  else entry (Fin.ofNat' 51 x.val) (Fin.ofNat' 51 y.val)

def completion : Coloring 52 51 where
  paint := completedEntry
  symm := by native_decide
  proper := by native_decide

theorem restrict_completion : restrict completion = coloring := by
  have h : ∀ x y : V, (restrict completion).paint x y = entry x y := by native_decide
  cases he : restrict completion with
  | mk paint symm proper =>
    have f : paint = entry := by simpa only [he] using funext (fun x => funext (h x))
    subst paint
    rfl

theorem even_exactly_34 : Exact completion 34 := by
  apply exact_of_upper _ (fun _ => even_lower (by decide) completion)
  apply upper_from_deletion
  rw [restrict_completion]
  obtain ⟨w, legal, size, works⟩ := exactly_34.1
  exact ⟨w, legal, size.le, works⟩

#print axioms rooted_count
#print axioms exactly_34
#print axioms even_exactly_34
end WildSieve.Endpoint750
