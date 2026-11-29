import Mathlib.Data.Finset.Card

namespace WildAffine16
set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev Partner := Array Nat
def bit (i : Nat) := 1 <<< i
def labels := List.range 16
def nonzero := List.range' 1 15
def dot (l x : Nat) := ((List.range 4).countP (fun i => l.testBit i && x.testBit i))%2
def affine (u l b : Nat) : Partner := (labels.map fun x =>
  x ^^^ b ^^^ (if dot l x == 1 then u else 0)).toArray

def partners : Array Partner := ((nonzero.map (affine 0 0)) ++
  nonzero.flatMap (fun u => nonzero.flatMap fun l =>
    if dot l u == 0 then nonzero.filterMap (fun b =>
      if b != u && dot l b == 0 then some (affine u l b) else none) else [])).toArray

def compatible (ps : Array Partner) (x y : Nat) := labels.all fun i => ps[x]![i]! != ps[y]![i]!

/-- Mark every four- or six-point support made of whole edges of a partner. -/
def closedTable (ps : Array Partner) : Array Nat := Id.run do
  let mut table := Array.replicate 65536 0
  for (p,i) in ps.toList.zipIdx do
    let edges := labels.filterMap (fun x => if x < p[x]! then some (bit x ||| bit p[x]!) else none)
    for (a,j) in edges.zipIdx do
      for (b,k) in (edges.take j).zipIdx do
        let pair := a ||| b
        table := table.modify pair (· ||| bit i)
        for c in edges.take k do
          table := table.modify (pair ||| c) (· ||| bit i)
  return table

def numbers (s : String) := (s.splitOn " ").filterMap String.toNat?
def dataRows (s : String) := ((s.splitOn "\n").filter (· != "")).map numbers
def layouts := dataRows (include_str "layouts.txt")
def blocksOK (g : List Nat) := g.length == 6 && g.head? == some 1 &&
  g.tail.all (fun v => (labels.countP (fun i => v.testBit i)) == 3) &&
  g.all (· < 65536) && g.foldl (· ||| ·) 0 == 65535

def failureBits (table : Array Nat) (g : List Nat) := g.zipIdx.foldl (fun v (a,j) =>
  (g.take j).foldl (fun w b => w ||| table[a ||| b]!) v) 0

def failures (ps : Array Partner) :=
  let tbl := closedTable ps
  (layouts.map fun g =>
    let bits := failureBits tbl g
    (List.range ps.size).filter (fun i => bits.testBit i)).toArray

structure Step where
  layout : Nat
  chosen : List Nat
  spoiled : List Nat
  children : List Nat
  deriving Inhabited

def steps : Array Step :=
  let fs := failures partners
  ((dataRows (include_str "branches.txt")).map fun l =>
    let i := l.head!
    let rest := l.tail
    ⟨i,rest.takeWhile (· != 0),fs[i]!,((rest.dropWhile (· != 0)).drop 1)⟩).toArray

def childOK (states : Array Step) (s : Step) (new j : Nat) : Bool :=
  j < states.size && s.chosen.length < states[j]!.chosen.length &&
    states[j]!.chosen.all (fun x => x == new || s.chosen.contains x)

def verified (co : Nat → Nat → Bool) (states : Array Step) (s : Step) : Bool :=
  s.chosen.length ≤ 8 && s.chosen.all (fun x => !(s.spoiled.contains x)) &&
    s.spoiled.all (fun y => !(s.chosen.all (co · y)) || s.children.any (childOK states s y))

/-- Any branch compatible with a real palette can be followed. A failure
    strictly increases the number of chosen colors, which is bounded by eight. -/
theorem extract (co : Nat → Nat → Bool) (states : Array Step)
    (allOK : ∀ j, j < states.size → verified co states states[j]! = true)
    (palette : List Nat) (disjoint : ∀ x ∈ palette, ∀ y ∈ palette, x ≠ y → co x y = true)
    (j : Nat) (hj : j < states.size) (selected : ∀ x ∈ states[j]!.chosen, x ∈ palette) :
    ∃ k, k < states.size ∧ ∀ y ∈ palette, y ∉ states[k]!.spoiled := by
  classical
  have check := allOK j hj
  simp only [verified, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, List.any_eq_true] at check
  by_cases good : ∀ y ∈ palette, y ∉ states[j]!.spoiled
  · exact ⟨j,hj,good⟩
  push_neg at good
  obtain ⟨y,yp,ys⟩ := good
  have works : states[j]!.chosen.all (co · y) = true := List.all_eq_true.mpr fun x hx =>
    disjoint x (selected x hx) y yp (fun eq => by
      subst x
      have bad := check.1.2 y hx
      rw [List.contains_iff_mem.mpr ys] at bad
      contradiction)
  have next := check.2 y ys
  simp [works] at next
  obtain ⟨k,_,ck⟩ := next
  simp only [childOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at ck
  exact extract co states allOK palette disjoint k ck.1.1 (fun x hx =>
    (ck.2 x hx).elim (fun h => h ▸ yp) (selected x))
termination_by 9-states[j]!.chosen.length
decreasing_by
  have c := ck
  simp only [childOK, Bool.and_eq_true, decide_eq_true_eq] at c
  have bound := allOK k c.1.1
  simp only [verified, Bool.and_eq_true, decide_eq_true_eq] at bound
  omega

def checkAll : Bool :=
  let ps := partners
  let table := steps
  let fs := failures ps
  ps.size == 645 && 0 < table.size && table[0]!.chosen == [15] && layouts.all blocksOK &&
    (List.range table.size).all (fun j => let s := table[j]!
      s.layout < layouts.length && s.spoiled == fs[s.layout]! && verified (compatible ps) table s)

theorem finite_certificate : checkAll = true := by native_decide

/-- Any edge-disjoint palette containing the normalized affine transvection
    admits a listed root-zero layout with no closed cut. -/
theorem normalized_palette (colors : List Nat) (pin : 15 ∈ colors)
    (disjoint : ∀ x ∈ colors, ∀ y ∈ colors, x ≠ y → compatible partners x y = true) :
    ∃ j, j < layouts.length ∧ ∀ y ∈ colors, y ∉ (failures partners)[j]! := by
  have data := finite_certificate
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at data
  have row := fun i (h : i < steps.size) => data.2 i (List.mem_range.mpr h)
  have root : 0 < steps.size := data.1.1.1.2
  have start : steps[0]!.chosen = [15] := data.1.1.2
  obtain ⟨q,hq,good⟩ := extract (compatible partners) steps (fun i h => (row i h).2)
    colors disjoint 0 root (by simpa [start] using pin)
  exact ⟨steps[q]!.layout,(row q hq).1.1,by rwa [←(row q hq).1.2]⟩

/-- A listed partition also handles every translation simultaneously. -/
theorem translations_clear : blocksOK layouts[0]! = true ∧
    (failures partners)[0]!.all (fun i => 15 ≤ i) = true := by native_decide

#print axioms normalized_palette
end WildAffine16
