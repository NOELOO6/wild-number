import UniversalLower

namespace WildCuts.OneExtra.CoreTest
open Finset WildExact WildDeletion EdgeWalk

def colored {n k : Nat} (g : Coloring n k) (c : Fin k) : List (Edge n) := (List.finRange n).flatMap fun x =>
  ((List.finRange n).filter fun y => decide (x<y ∧ g.paint x y=c)).map fun y => (x,y)

private theorem color_step {n k : Nat} (g : Coloring n k) (c : Fin k) {x y : Fin n} (h : (x,y)∈colored g c) :
    x≠y ∧ g.paint x y=c := by
  obtain ⟨a,_,b,hb,eq⟩ := (by simpa only [colored,List.mem_flatMap,List.mem_map] using h :
    ∃ a∈List.finRange n,∃ b∈(List.finRange n).filter (fun z => decide (a<z ∧ g.paint a z=c)),(a,b)=(x,y))
  cases eq
  obtain ⟨lt,clr⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
  exact ⟨lt.ne,clr⟩

theorem to_graph {n k} (g : Coloring n k) (w : List (Edge n)) (c : Fin k) {x y}
    (h : Walk (Adj (w++colored g c)) x y) : Walk (Joined g w.toFinset c) x y := by
  have f {u v : Fin n} (e : (u,v)∈w++colored g c) : Joined g w.toFinset c u v := by
    rcases List.mem_append.mp e with e|e
    · exact Or.inl (Or.inl (List.mem_toFinset.mpr e))
    · exact Or.inr (color_step g c e)
  exact Walk.mapInto id (fun _ _ hit => .step (.stay _) (hit.elim f (fun e => joined_symm g (f e)))) h

theorem winner {n : Nat} (g : Coloring n n) (hn : 3≤n) (w : List (Edge n))
    (leg : ∀ e∈w.toFinset,e.1<e.2) (cost : w.toFinset.card≤(2*n+2)/3)
    (paths : ∀ c,passes ⟨0,by omega⟩ (w++colored g c)=true) : Exact g ((2*n+2)/3) := by
  apply exact_of_upper ⟨w.toFinset,leg,cost,fun c x y => to_graph g w c (connected_of_passes _ _ (paths c) x y)⟩
  exact fun _ => odd_lower hn g

end WildCuts.OneExtra.CoreTest
