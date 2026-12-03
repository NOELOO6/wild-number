import Std
namespace RainbowFive
set_option maxHeartbeats 0

def bit (i : Nat) := (1 : Nat) <<< i
def choose : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _+1 => []
  | n+1, k+1 => choose n (k+1) ++ (choose n k).map (fun s => s ||| bit n)
def sets := (choose 16 5).toArray
def matching := (Array.range 8).map (fun i => bit (2*i) ||| bit (2*i+1))
def repeats (s : Nat) (m : Array Nat) := ((m.filter (fun e => e &&& s == e)).size == 2)
def degrees (xs : Array Nat) := (Array.range 16).map (fun v => (xs.filter (·.testBit v)).size)

-- An alternating component of length 2*k is placed on 2*k consecutive vertices.
def second (parts : List Nat) := Id.run do
  let mut base := 0
  let mut out := #[]
  for k in parts do
    for i in [:k] do
      out := out.push (bit (base+2*i+1) ||| bit (base+((2*i+2)%(2*k))))
    base := base+2*k
  return out
def parts : Nat → Nat → List (List Nat)
  | 0, left => if left == 0 then [[]] else []
  | k+1, left => if left == 0 then [[]] else
      ((List.range (left+1)).filter (· >= 2)).flatMap fun i =>
        ((parts k (left-i)).filter (fun tail => tail.all (i ≤ ·))).map (i :: ·)

theorem one_color : (degrees sets).all (· == 1365) = true ∧
    (degrees (sets.filter (fun s => repeats s matching))).all (· == 105) = true := by native_decide
theorem two_colors : (parts 4 8).length = 7 ∧
    (parts 4 8).all (fun p =>
      (degrees (sets.filter (fun s => repeats s matching && repeats s (second p)))).all
        (fun n => decide (5 ≤ n))) = true := by native_decide

-- The two sums count repeated colors and unordered pairs of repeated colors.
theorem rainbow_from_moments (n₀ n₁ n₂ n₃ n₄ n₅ : Nat)
    (total : n₀+n₁+n₂+n₃+n₄+n₅ = 1365)
    (single : n₁+2*n₂+3*n₃+4*n₄+5*n₅ = 1575)
    (pairs : 525 ≤ n₂+3*n₃+6*n₄+10*n₅) : 0 < n₀ := by omega

theorem extend_rainbow_five (repeats : Fin 11 → Nat)
    (total : ((List.finRange 11).map repeats).sum = 30) :
    ∃ i, repeats i ≤ 2 := by
  apply Classical.byContradiction
  intro neg
  have h (i : Fin 11) : 2 < repeats i := by
    exact Nat.lt_of_not_ge (fun x => neg ⟨i,x⟩)
  have bound (xs : List (Fin 11)) : 3 * xs.length ≤ (xs.map repeats).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have := h a
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have := bound (List.finRange 11)
  simp at this
  omega

-- Two disjoint pairs of edges per repeated color. A double is a 15-bit
-- edge mask, and the two color names may be exchanged.
def sixEdges := (Array.range 6).flatMap fun i =>
  ((Array.range 6).filter (i < ·)).map fun j => (i,j)
def edgeId (a b : Nat) := sixEdges.toList.idxOf (min a b,max a b)
def double (a b c d : Nat) := bit (edgeId a b) ||| bit (edgeId c d)
def allDoubles := sixEdges.flatMap fun (a,b) => sixEdges.filterMap fun (c,d) =>
  if a < c && a != d && b != c && b != d then some (double a b c d) else none
def unordered (a b : Nat) := min a b * 32768 + max a b
def sym : Nat → Array (Array Nat)
  | 0 => #[#[]]
  | k+1 => (sym k).flatMap fun p =>
    ((Array.range 6).filter fun i => !p.contains i).map (fun i => p.push i)
def ren (p : Array Nat) (a b c d : Nat) := double p[a]! p[b]! p[c]! p[d]!
def twoOrbits := (sym 6).foldl (fun (t : Std.HashSet Nat) p =>
  let red := ren p 0 1 2 3
  #[ren p 0 2 1 3, ren p 0 2 1 4, ren p 0 2 4 5, ren p 0 4 2 5].foldl
    (fun s blue => s.insert (unordered red blue)) t) {}
theorem four_two_double_shapes : allDoubles.size = 45 ∧ twoOrbits.size = 765 ∧
    allDoubles.all (fun a => allDoubles.all fun b =>
      a &&& b != 0 || twoOrbits.contains (unordered a b)) = true := by native_decide

#print axioms rainbow_from_moments
end RainbowFive
