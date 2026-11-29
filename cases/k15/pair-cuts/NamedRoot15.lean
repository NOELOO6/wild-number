import Mathlib.Data.Finset.Card

namespace NamedRoot15

/-- Upper bound on avoiding subdivisions of a closed six-set, times the
    second-moment bound on avoiding partitions of its nine-point complement.
    s counts unordered pairs of exterior forbidden triples with two common points. -/
def localCost (h v s : Nat) : Int :=
  let k : Int := v / 3
  let r : Int := (3*v) % 9
  let n : Int := v
  ((10-(h+1)/2 : Nat) : Int) *
    (280-10*n+n*(n-1)/2-9*(k*(k-1)/2)-r*k+s)

def price (h v s : Nat) : Int := 33600-912*(h : Int)-1032*(v : Int)+104*(s : Int)

private def localRow (h v s : Nat) : Bool :=
  decide (4 ≤ v ∧ h+v ≤ 24 ∧ 3*v ≤ 36+s ∧ s ≤ 3*v → 12*localCost h v s ≤ price h v s)

private theorem local_table :
    (List.range 13).all (fun h => (List.range 25).all (fun v =>
      (List.range 73).all (localRow h v))) = true := by native_decide

theorem local_price (h v s : Nat) (hh : h ≤ 12) (hv : 4 ≤ v) (ht : h+v ≤ 24)
    (hl : 3*v ≤ 36+s) (hs : s ≤ 3*v) : 12*localCost h v s ≤ price h v s := by
  have a := List.all_eq_true.mp local_table h (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a v (List.mem_range.mpr (by omega))
  have c := List.all_eq_true.mp b s (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true c) ⟨hv, ht, hl, hs⟩

/-- Three times the lower bound on root-clear partitions. In the second
    disjoint-pair estimate the repeated-copy terms cancel with positive slack. -/
def rootLower (m p : Nat) : Int :=
  let e : Int := 105-(m : Int)
  let q := (3*e)/15
  let r := (3*e)%15
  let square := 15*q*q+r*(2*q+1)
  let mixed := max 0 (26*(p : Int)-126*e+2*square)
  let pairs := 5250-100*e
  3*(1401400-15400*(m : Int))+10*mixed+
    max (310*max 0 pairs) (310*pairs+5*948*e)

/-- Twelve times the upper bound on all failure incidences, counting the
    failures in a specified palette of b colors a second time. -/
def failureUpper (m p b : Nat) : Int :=
  let e := 105-m
  let eh := min (3*e) (min (14*b) (e+b*(b-1)))
  let ep := min (3*e) (min (14*b) (eh+e))
  let n : Int := m
  let z : Int := b
  let u : Int := eh
  let w : Int := ep
  let inside := 24*n-420+z*(n+35)+u-4*w
  let outside := 96*n+420+z*(280+4*n)-6*(u+w)
  let overlap4 := 4*(60+z)*(p : Int)+
    9*(2*(189*z+min (105*z) (p : Int))-11*w-10*u)
  (525+35*z)*33600-912*inside-1032*outside+26*overlap4

def guarantee (b : Nat) : Nat := 68600-20678*b

private def row (i j b : Nat) : Bool :=
  let m := 35+i
  let p := j
  decide (3*m ≤ 105+p ∧ 6*m ≤ 315+p ∧ 2*p+315 ≤ 9*m →
    24*(guarantee b : Int) ≤ 8*rootLower m p-failureUpper m p b)

private theorem all_rows :
    (List.range 71).all (fun i => (List.range 316).all (fun j =>
      (List.range 4).all (row i j))) = true := by native_decide

theorem near_count (m p b : Nat) (lo : 35 ≤ m) (hi : m ≤ 105) (hb : b ≤ 3)
    (p₁ : 3*m ≤ 105+p) (p₂ : 6*m ≤ 315+p) (p₃ : 2*p+315 ≤ 9*m)
    (rooted good weighted : Int) (hr : rootLower m p ≤ 3*rooted)
    (hf : 12*weighted ≤ failureUpper m p b) (hc : 2*(rooted-good) ≤ weighted) :
    (guarantee b : Int) ≤ good := by
  have a := List.all_eq_true.mp all_rows (m-35) (List.mem_range.mpr (by omega))
  have d := List.all_eq_true.mp a p (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp d b (List.mem_range.mpr (by omega))
  have eq : 35+(m-35) = m := by omega
  simp only [row, eq, decide_eq_true_eq] at t
  have := t ⟨p₁,p₂,p₃⟩
  omega

end NamedRoot15
