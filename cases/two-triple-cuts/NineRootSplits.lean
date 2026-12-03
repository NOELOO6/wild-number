import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WildNineRootSplits

/-- The quadratic maximum for a fixed total distributed into boxes of capacity m. -/
private def boxSquare (m s : Nat) : Nat := (s / m) * m^2 + (s % m)^2

private theorem box_step (m x : Fin 13) (s : Fin 109) (hm : 0 < m.val) (hx : x.val ≤ m.val) :
    x.val^2 + boxSquare m.val s.val ≤ boxSquare m.val (x.val+s.val) := by
  revert hm hx m x s
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
    decide

private theorem boxes (m : Nat) (hm : 0 < m) (hu : m ≤ 12) (xs : List Nat)
    (hx : ∀ x ∈ xs, x ≤ m) (hs : xs.sum ≤ 108) :
    (xs.map (fun x => x^2)).sum ≤ boxSquare m xs.sum := by
  induction xs with
  | nil => simp [boxSquare]
  | cons x xs ih =>
    have small := hx x (by simp)
    have hs' : x + xs.sum ≤ 108 := by simpa using hs
    have tail := ih (fun y hy => hx y (by simp [hy])) (by omega)
    have step := box_step ⟨m,by omega⟩ ⟨x,by omega⟩ ⟨xs.sum,by simp at hs; omega⟩ hm small
    simpa using (Nat.add_le_add_left tail (x^2)).trans step

private theorem sum_shift (xs : List Nat) (l : Nat) :
    (xs.map (fun x => l+x)).sum = xs.length*l + xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul]; omega

private theorem square_shift (xs : List Nat) (l : Nat) :
    (xs.map (fun x => (l+x)^2)).sum =
      xs.length*l^2 + 2*l*xs.sum + (xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

def lower (b : Nat) := b-24
def upper (coarse : Bool) : Nat := if coarse then 11 else 12
private def target (coarse : Bool) : Nat := if coarse then 36 else 16
private def ceilingSquare (b u : Nat) : Nat :=
  let l := lower b
  let e := 3*b - 9*l
  9*l^2 + 2*l*e + boxSquare (u-l) e

private theorem degree_ceiling (xs : List Nat) (b u : Nat) (uSmall : u ≤ 12)
    (len : xs.length = 9) (total : xs.sum = 3*b)
    (interval : ∀ x ∈ xs, lower b ≤ x ∧ x ≤ u) (hb : b ≤ 36) :
    (xs.map (fun x => x^2)).sum ≤ ceilingSquare b u := by
  let l := lower b
  let es := xs.map (fun x => x-l)
  have bound : ∀ x ∈ es, x ≤ u-l := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact Nat.sub_le_sub_right (interval y hy).2 _
  have size : es.length = 9 := by simp [es,len]
  have back : es.map (fun x => l+x) = xs := by
    change (xs.map _).map _ = xs
    rw [List.map_map]
    calc
      _ = xs.map id := by
        apply List.map_congr_left
        intro a ha
        have := (interval a ha).1
        change l + (a-l) = a
        exact Nat.add_sub_of_le this
      _ = _ := List.map_id _
  have tot := sum_shift es l
  rw [back,total,size] at tot
  have eSum : es.sum = 3*b - 9*l := by omega
  have sq := square_shift es l
  have lhs : es.map (fun x => (l+x)^2) = xs.map (fun x => x^2) := by
    conv_rhs => rw [← back]
    simp
  rw [lhs,size] at sq
  by_cases pos : 0 < u-l
  · have cap := boxes (u-l) pos (by omega) es bound (by omega)
    unfold ceilingSquare
    change _ ≤ 9*l^2 + 2*l*(3*b-9*l) + boxSquare (u-l) (3*b-9*l)
    rw [←eSum,sq]
    omega
  · have zero : (es.map (fun x => x^2)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have := bound y hy
      have : y = 0 := by omega
      simp [this]
    unfold ceilingSquare
    change _ ≤ 9*l^2 + 2*l*(3*b-9*l) + boxSquare (u-l) (3*b-9*l)
    rw [←eSum,sq,zero]
    omega

private theorem numerical_check (b : Fin 37) (c : Bool) (hb : c = true → b.val ≤ 27) :
    let t := target c - 1
    30*b.val + 3*t < 840 ∨
    4*b.val^2 > 4*b.val + 4*(30*b.val + 3*t - 840) + 3*ceilingSquare b.val (upper c) := by
  revert hb b c
  decide

/-- The exact nine-point counting conclusion, from the degree totals and the
two incidence counts. The Boolean records whether coarse connectivity holds. -/
theorem clean_completion_bound (c : Bool) (b pairs good : Nat) (degrees : List Nat)
    (cap : b ≤ 36) (coarse : c = true → b ≤ 27)
    (len : degrees.length = 9) (total : degrees.sum = 3*b)
    (interval : ∀ x ∈ degrees, lower b ≤ x ∧ x ≤ upper c)
    (disjoint : 4*b^2 ≤ 4*b + 4*pairs + 3*(degrees.map (fun x => x^2)).sum)
    (splits : 840+pairs ≤ 30*b+3*good) : (if c then 36 else 16) ≤ good := by
  have h := degree_ceiling degrees b (upper c) (by cases c <;> decide) len total interval cap
  have chk := numerical_check ⟨b,by omega⟩ c coarse
  change target c ≤ good
  by_contra! fail
  change 30*b + 3*(target c-1) < 840 ∨
    4*b^2 > 4*b + 4*(30*b + 3*(target c-1) - 840) + 3*ceilingSquare b (upper c) at chk
  rcases chk with chk | chk <;> omega

/-- Local contribution of a partition with zero, one, two, or three forbidden triples.
Every ordered pair of disjoint forbidden triples determines its partition. -/
theorem partition_score (i : Fin 4) :
    3 + i.val*(i.val-1) ≤ 3*i.val + 3*(if i.val=0 then 1 else 0) := by
  revert i; decide

/-- The diagonal is removed separately when summing the disjointness identity. -/
theorem overlap_score (i : Fin 3) :
    (if i.val = 0 then 1 else 0) + i.val = 1 + i.val*(i.val-1)/2 := by
  revert i; decide

/-- Cauchy–Schwarz for the eight pair-degrees at one vertex. Summing over all
nine vertices counts the square of every unordered pair-degree twice. -/
theorem pair_degree_cauchy (a b c d e f g h : Int) :
    (a+b+c+d+e+f+g+h)^2 ≤ 8*(a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2) := by
  have two (u v : Int) : (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u-v)]
  have ab := two a b
  have cd := two c d
  have ef := two e f
  have gh := two g h
  have abcd := two (a+b) (c+d)
  have efgh := two (e+f) (g+h)
  have all := two ((a+b)+(c+d)) ((e+f)+(g+h))
  have eq : a+b+c+d+e+f+g+h = ((a+b)+(c+d))+((e+f)+(g+h)) := by ring
  rw [eq]
  omega

#print axioms pair_degree_cauchy
#print axioms clean_completion_bound
#print axioms partition_score
#print axioms overlap_score

end WildNineRootSplits
