import PairPrices16
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

namespace WildPairs16.Residual
open Finset
set_option maxRecDepth 300000
set_option maxHeartbeats 0

/-- On a residual ring cycle the number of edges of one color on two
    consecutive bundles sums to two, hence repeats every two steps. -/
theorem repeat_two (x : ℕ → ℕ) (deg : ∀ i, x i + x (i+1) = 2) (i : ℕ) :
    x (i+2) = x i := by
  have h := deg i
  have h' := deg (i+1)
  change x (i+1) + x (i+2) = 2 at h'
  omega

theorem odd_cycle_split (x : ℕ → ℕ) (deg : ∀ i, x i + x (i+1) = 2)
    (k : ℕ) (closed : x (2*k+1) = x 0) : ∀ i, x i = 1 := by
  have two (j : ℕ) : x (2*j+1) = x 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega, repeat_two x deg]
      exact ih
  have start : x 0 + x 1 = 2 := deg 0
  have eq := two k
  intro i
  induction i with
  | zero => exact (show x 0 = 1 by omega)
  | succ i ih =>
    have h := deg i
    change x (i+1) = 1
    omega

/-- If the costs of the exceptional pair together and the other colors
    separately sum to less than the weight of all tickets, one ticket works. -/
theorem winning_ticket {T C : Type*} [Fintype T] [Fintype C]
    (mass : T → ℕ) (pairFails : T → Bool) (fails : C → T → Bool)
    (budget : (∑ t, if pairFails t then mass t else 0) +
      (∑ c, ∑ t, if fails c t then mass t else 0) < ∑ t, mass t) :
    ∃ t, 0 < mass t ∧ pairFails t = false ∧ ∀ c, fails c t = false := by
  classical
  by_contra! none
  have lower (t : T) : mass t ≤ (if pairFails t then mass t else 0) +
      ∑ c, if fails c t then mass t else 0 := by
    by_cases pos : 0 < mass t
    · cases h : pairFails t with
      | true => simp [h]
      | false =>
        obtain ⟨c, hc⟩ := none t pos h
        have term := Finset.single_le_sum (s := (Finset.univ : Finset C))
          (f := fun c => if fails c t then mass t else 0)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ c)
        simpa [h, hc] using term
    · simp [Nat.eq_zero_of_not_pos pos]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset T)) (fun t _ => lower t)
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun t c => if fails c t then mass t else 0)] at h
  exact (Nat.not_lt_of_ge h) budget

/-- A symbol 4*k+mode represents one cycle of k teams. Mode zero is a
    doubled edge, one is a split, and two or three give alternating bundles. -/
def symbols (k : Nat) : List Nat :=
  if k == 2 then [8] else if k < 3 then [] else if k%2 == 1 then [4*k+1]
  else [4*k+1,4*k+2,4*k+3]

def words : Nat → Nat → List (List Nat)
  | 0, n => if n == 0 then [[]] else []
  | fuel+1, n => if n == 0 then [[]] else (List.range (n+1)).flatMap fun k =>
      (symbols k).flatMap fun a => (words fuel (n-k)).map (a :: ·)

def forms := (words 4 8).filter (fun f => f.tail == f.tail.mergeSort)

def portEdges (form : List Nat) (color : Nat) : List (Nat × Nat) := Id.run do
  let mut pos := 0
  let mut edges := []
  for code in form do
    let k := code/4
    let mode := code%4
    if mode == 0 then
      for x in [0,1] do edges := (2*pos+x,2*(pos+1)+(x ^^^ color)) :: edges
    else
      for i in [:k] do
        let u := pos+i
        let v := pos+(i+1)%k
        if mode == 1 then
          edges := (2*u+1-color,2*v+color) :: edges
        else if i%2 == color then
          let phase := if mode == 3 && i+1 == k then 1 else 0
          for x in [0,1] do edges := (2*u+x,2*v+(x ^^^ phase)) :: edges
    pos := pos+k
  return edges

def remaining (form : List Nat) : Array Int := Id.run do
  -- The anchor color uses all eight individual team edges.
  let mut cap := (teams.flatMap fun i => (List.range' i (8-i)).map
    fun j => if i == j then (0 : Int) else 2).toArray
  let mut pos := 0
  for code in form do
    let k := code/4
    for i in [:k] do
      let u := pos+i
      let v := pos+(i+1)%k
      cap := cap.modify (edgeIndex (min u v) (max u v)) (·-1)
    pos := pos+k
  return cap

def pairTable (form : List Nat) : Array Nat := Id.run do
  let mut tab := Array.replicate 65536 0
  for flip in [:128] do
    let pt := fun i : Nat => i ^^^ (((2*flip) >>> (i/2))%2)
    for color in [0,1] do
      let es := (portEdges form color).map fun (x,y) => edgeBits (pt x) (pt y)
      for (a,j) in es.zipIdx do
        for (b,k) in (es.take j).zipIdx do
          let both := a ||| b
          tab := tab.modify both (· ||| bit flip)
          for c in es.take k do tab := tab.modify (both ||| c) (· ||| bit flip)
  return tab

def exceptionalCost (tab : Array Nat) (d : Array Nat) : Nat := Id.run do
  let mut blocks := Array.replicate 6 0
  for (g,i) in d.toList.zipIdx do blocks := blocks.modify g (· ||| bit i)
  let mut fails := 0
  for (a,j) in blocks.toList.zipIdx do
    for b in blocks.toList.take j do fails := fails ||| tab[a ||| b]!
  let mut total := 0
  for _ in [:8] do
    total := total+pop16 (fails%65536)
    fails := fails >>> 16
  return total

def records := (lines (include_str "residual-prices.txt")).filterMap fun line =>
  match line.splitOn "|" with
  | [f,p,w] => some (numbers f, ((p.splitOn " ").filterMap String.toInt?).toArray,
      zipWeights (numbers w))
  | _ => none

def good (rows : Array ByteArray) (form : List Nat) (prices : Array Int)
    (weights : List (Nat × Nat)) : Bool := Id.run do
  if prices.size != 36 || !weights.all (fun (d,w) => d < designs.size && w > 0) then return false
  let cap := remaining form
  if cap.any (· < 0) then return false
  let tab := pairTable form
  let mut upper : Int := 0
  let mut total : Nat := 0
  for (d,w) in weights do
    upper := upper + (w*(exceptionalCost tab designs[d]! + 8*rows[d]![0]!.toNat) : Nat)
    total := total+w
  for j in [:36] do upper := upper + prices[j]!*cap[j]!
  let mut excess : Int := 0
  for (p,i) in patterns.toList.zipIdx do
    let coords := (coordinates p).tail
    if coords.all (fun j => cap[j]! > 0) then
      let damage : Nat := weights.foldl (fun acc (d,w) => acc+8*w*rows[d]![i]!.toNat) 0
      let charge : Int := coords.foldl (fun acc j => acc+prices[j]!) 0
      excess := max excess ((damage : Int)-charge)
  return total > 0 && 25*(upper+12*excess) ≤ 24*(128*(total : Int))

def check : Bool :=
  let rows := priceRows
  forms.length == 29 && (records.map (·.1)).mergeSort == forms.mergeSort &&
    records.all (fun (f,p,w) => good rows f p w)

theorem all_29_budgets : check = true := by native_decide
#print axioms odd_cycle_split
#print axioms winning_ticket
#print axioms all_29_budgets
end WildPairs16.Residual
