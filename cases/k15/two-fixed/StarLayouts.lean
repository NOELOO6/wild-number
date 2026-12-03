import StarRealizations

namespace WildRingParity.Stars
open Finset
def named (c : Nat) : C 7 :=
  if c=0 then none else some (⟨((c-1)/2)%7,by omega⟩, (c-1)%2==1)

private def edgeMasks (s : Sample) (c : C 7) : Array Nat := Id.run do
  let mut a := #[]
  for v in [:16] do
    let w := code (table s c (decode v))
    if v<w then a := a.push ((1 <<< v) ||| (1 <<< w))
  return a

/-- Each entry proposes an example and a color. The proposal is checked on
the actual matching before it can rule out a cut. -/
private def proposals (t : Case) : Array Nat := Id.run do
  let mut found := Array.replicate 65536 0
  for s in List.finRange 190 do
    if frame s=t then
      for c in [:15] do
        let row := edgeMasks s (named c)
        let id := 1+15*s.val+c
        for i in [:row.size] do
          for j in [:i] do
            let q := row[i]! ||| row[j]!
            found := found.set! q id
            for k in [:j] do found := found.set! (q ||| row[k]!) id
  return found

def Seals (F : Palette 7) (c : C 7) (q : Nat) : Prop :=
  ∀ x, q.testBit (code x)=true → q.testBit (code (F.f c x))=true
instance (F : Palette 7) (c : C 7) (q : Nat) : Decidable (Seals F c q) := by
  unfold Seals; infer_instance

private def chosen (id : Nat) : Sample := ⟨((id-1)/15)%190,by omega⟩
private def valid (t : Case) (q id : Nat) : Bool :=
  id != 0 && frame (chosen id)==t && decide (Seals (palette (chosen id)) (named ((id-1)%15)) q)

private def flags (t : Case) : Vector Bool 65536 :=
  let p := proposals t
  Vector.ofFn (fun q : Fin 65536 => valid t q.val p[q.val]!)

private def bank : Vector (Vector Bool 65536) 21 := Vector.ofFn flags
def blocked (t : Case) (q : Nat) : Bool :=
  if h : q<65536 then (bank.get t).get ⟨q,h⟩ else false

private theorem get_make {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem blocked_sound (t : Case) (q : Nat) (h : blocked t q=true) :
    ∃ F : Palette 7, Fits t F ∧ ∃ c, Seals F c q := by
  by_cases bound : q<65536
  · simp only [blocked,dif_pos bound,bank,flags,get_make] at h
    obtain ⟨left,good⟩ := Bool.and_eq_true_iff.mp h
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp left).2
    refine ⟨palette (chosen ((proposals t)[q]!)),?_,_,of_decide_eq_true good⟩
    have fit := fits (chosen ((proposals t)[q]!))
    rwa [eq] at fit
  · simp only [blocked,dif_neg bound,Bool.false_eq_true] at h

def triples (root : Fin 16) : List Nat := Id.run do
  let mut result := []
  for a in [:16] do
    for b in [:a] do
      for c in [:b] do
        if a != root.val && b != root.val && c != root.val then
          result := ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)) :: result
  return result

private def compatible (t : Case) (a b : Nat) : Bool :=
  a<b && a &&& b == 0 && !blocked t (a ||| b)

private def clique (ok : Nat → Nat → Bool) : Nat → List Nat → Bool
  | 0,_ => true
  | n+1,xs => xs.any (fun x => clique ok n (xs.filter (ok x)))

private theorem clique_of (ok : Nat → Nat → Bool) (ys xs : List Nat) (sub : ys ⊆ xs)
    (rel : ys.Pairwise (fun a b => ok a b=true)) : clique ok ys.length xs = true := by
  induction ys generalizing xs with
  | nil => rfl
  | cons a rest ih =>
    apply List.any_eq_true.mpr
    refine ⟨a,sub (by simp),ih _ ?_ (List.pairwise_cons.mp rel).2⟩
    intro x hx
    exact List.mem_filter.mpr ⟨sub (by simp [hx]), (List.pairwise_cons.mp rel).1 x hx⟩

private def choices (t : Case) (r : Fin 16) :=
  (triples r).filter fun a => !blocked t ((1 <<< r.val) ||| a)

/-- This finite check uses 190 proper one-factorizations and all sixteen
choices of deletion in each of the 21 star types. -/
theorem exhausted : ∀ t : Case, ∀ r : Fin 16,
    clique (compatible t) 5 (choices t r)=false := by native_decide

/-- Five disjoint triple masks listed in increasing order always have a
two-block cut sealed by an actual coloring with the prescribed two stars. -/
theorem no_uniform_triples (t : Case) (r : Fin 16) (ys : List Nat)
    (len : ys.length=5) (trip : ys ⊆ triples r)
    (order : ys.Pairwise (fun a b => a<b ∧ a &&& b=0)) :
    ∃ F : Palette 7, Fits t F ∧ ∃ c,
      (∃ a ∈ ys, Seals F c ((1 <<< r.val) ||| a)) ∨
      (∃ a ∈ ys, ∃ b ∈ ys, a<b ∧ Seals F c (a ||| b)) := by
  classical
  by_contra never
  have no1 (a) (ha : a ∈ ys) : blocked t ((1 <<< r.val) ||| a) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨F,fit,c,cl⟩ := blocked_sound _ _ h
    exact never ⟨F,fit,c,.inl ⟨a,ha,cl⟩⟩
  have no2 (a b) (ha : a ∈ ys) (hb : b ∈ ys) (lt : a<b) : blocked t (a ||| b)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨F,fit,c,cl⟩ := blocked_sound _ _ h
    exact never ⟨F,fit,c,.inr ⟨a,ha,b,hb,lt,cl⟩⟩
  have all : ys ⊆ choices t r := fun _ ha => List.mem_filter.mpr ⟨trip ha,by simp [no1 _ ha]⟩
  have rel : ys.Pairwise (fun a b => compatible t a b=true) :=
    order.imp_of_mem (fun ha hb h => by simp [compatible,h.1,h.2,no2 _ _ ha hb h.1])
  have test := clique_of _ _ _ all rel
  rw [len,exhausted] at test
  contradiction

#print axioms no_uniform_triples
end WildRingParity.Stars
