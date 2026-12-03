import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset

namespace WildNineObstruction
open Finset
abbrev Point := Fin 9
abbrev Pair := Point × Point

private def rows : List (List Pair) :=
  [[(1,3),(2,4),(5,8)],[(0,4),(2,3),(7,8)],[(0,3),(1,4),(6,8)],
   [(0,8),(4,5),(6,7)],[(1,8),(3,6),(5,7)],[(0,1),(2,8),(3,7)],
   [(0,2),(3,5),(4,7)],[(1,2),(3,4),(5,6)],[(0,6),(1,5),(2,7)]]

private def row (i : Point) : List Pair := rows[i.val]!
private def roots : Finset (Finset Point) :=
  ((List.finRange 9).flatMap fun i => (row i).map fun e => ({i,e.1,e.2} : Finset Point)).toFinset
private def extras : Finset (Finset Point) :=
  {{0,1,6},{0,1,7},{0,2,5},{0,2,7},{0,4,8},{0,7,8},{1,2,5},{1,2,6},{1,3,8},{1,6,8},
   {2,3,8},{2,4,8},{4,5,6}}
private def triples := (univ : Finset Point).powersetCard 3

/-- Proper rooted local matchings with three ordinary edges in each color. -/
theorem local_matchings : (∀ c : Point, (row c).length = 3 ∧
    ((row c).flatMap fun e => [e.1,e.2]).Nodup ∧
    (∀ e ∈ row c, e.1 < e.2 ∧ e.1 ≠ c ∧ e.2 ≠ c)) ∧
    ((List.finRange 9).flatMap row).Nodup := by native_decide

theorem sizes : roots.card = 27 ∧ extras.card = 13 ∧ Disjoint roots extras := by native_decide

/-- All subdivisions are hit in this local model. The extras are designated
triples, with no assumption that a global coloring produces their cuts. -/
theorem hit_partitions : ∀ a ∈ triples, ∀ b ∈ triples, Disjoint a b →
    a ∈ roots ∪ extras ∨ b ∈ roots ∪ extras ∨ univ \ (a ∪ b) ∈ roots ∪ extras := by
  native_decide

#print axioms local_matchings
#print axioms sizes
#print axioms hit_partitions
end WildNineObstruction
