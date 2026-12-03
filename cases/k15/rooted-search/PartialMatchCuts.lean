import Factors

namespace WildPartialCuts
open Finset WildSieve
variable {V C : Type} [LinearOrder V] [Fintype V] [DecidableEq C]

/-- A row gives the endpoints and the color of a known edge. -/
abbrev Entry (V C : Type) := V × V × C

def agrees (F : Factor V C) (K : List (Entry V C)) :=
  ∀ e ∈ K, F.f e.2.2 e.1 = e.2.1

def permits (e : Entry V C) (c : C) (a b : V) : Prop :=
  if e.2.2 = c then
    (a=e.1 → b=e.2.1) ∧ (b=e.1 → a=e.2.1) ∧
    (a=e.2.1 → b=e.1) ∧ (b=e.2.1 → a=e.1)
  else ¬((a=e.1 ∧ b=e.2.1) ∨ (b=e.1 ∧ a=e.2.1))

instance (e : Entry V C) (c : C) (a b : V) : Decidable (permits e c a b) := by
  unfold permits
  infer_instance

def possibleMates (K : List (Entry V C)) (c : C) (a : V) : Finset V :=
  univ.filter (fun b => a ≠ b ∧ ∀ e ∈ K, permits e c a b)

theorem mate_mem (F : Factor V C) {K : List (Entry V C)} (fits : agrees F K)
    (c : C) (a : V) : F.f c a ∈ possibleMates K c a := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,F.moving c a,?_⟩
  rintro ⟨x,y,d⟩ he
  have h : F.f d x=y := fits (x,y,d) he
  have rev : F.f d y=x := h ▸ F.invol d x
  change (if d=c then _ else _)
  by_cases same : d=c
  · subst d
    rw [if_pos rfl]
    refine ⟨fun eq => eq ▸ h,?_,fun eq => eq ▸ rev,?_⟩
    · intro eq
      exact (F.invol c a).symm.trans ((congrArg (F.f c) eq).trans h)
    · intro eq
      exact (F.invol c a).symm.trans ((congrArg (F.f c) eq).trans rev)
  · rw [if_neg same]
    rintro (⟨hx,hy⟩|⟨hy,hx⟩)
    · exact same (F.unique x (h.trans (hx ▸ hy).symm))
    · exact same (F.unique y (rev.trans (hx ▸ hy).symm))

/-- Exhaustively pair off an endpoint inside the side under test. Fuel
exhaustion returns true, so it can only weaken the exclusion. -/
def canPair (D : V → Finset V) : Nat → Finset V → Bool
  | 0, _ => true
  | fuel+1, S => if h : S.Nonempty then
    let a := S.min' h
    decide (∃ b ∈ S.erase a ∩ D a, canPair D fuel ((S.erase a).erase b) = true)
    else true

omit [Fintype V] in
theorem canPair_of_closed (f : V → V) (inv : Function.Involutive f)
    (moving : ∀ v, v ≠ f v) (D : V → Finset V) (allow : ∀ x, f x ∈ D x)
    (fuel : Nat) (S : Finset V) (closed : Closed f S) : canPair D fuel S = true := by
  induction fuel generalizing S with
  | zero => rfl
  | succ fuel ih =>
    rw [canPair]
    split
    · rename_i h
      let a := S.min' h
      have mem : a ∈ S := S.min'_mem h
      apply decide_eq_true
      refine ⟨f a,mem_inter.mpr ⟨mem_erase.mpr ⟨(moving a).symm,closed a mem⟩,allow a⟩,ih _ ?_⟩
      intro x hx
      obtain ⟨nfa,hx⟩ := mem_erase.mp hx
      obtain ⟨na,inS⟩ := mem_erase.mp hx
      apply mem_erase.mpr
      refine ⟨fun eq => na (inv.injective eq),mem_erase.mpr ⟨?_,closed x inS⟩⟩
      intro eq
      exact nfa ((inv x).symm.trans (congrArg f eq))
    · rfl

/-- In a closed cut the actual perfect matching must pair off both sides.
Ruling out either side is sufficient, including when the larger side
provides the obstruction. -/
theorem open_of_test (F : Factor V C) {K : List (Entry V C)} (fits : agrees F K)
    (c : C) (S : Finset V) (fuel : Nat)
    (test : (canPair (possibleMates K c) fuel S && canPair (possibleMates K c) fuel Sᶜ) = false) :
    ¬ Closed (F.f c) S := by
  intro cl
  have co : Closed (F.f c) Sᶜ := fun x hx => mem_compl.mpr (fun h =>
    mem_compl.mp hx ((F.invol c x) ▸ cl (F.f c x) h))
  have good := canPair_of_closed (F.f c) (F.invol c) (F.moving c) (possibleMates K c)
    (mate_mem F fits c) fuel
  rw [good S cl,good Sᶜ co] at test
  contradiction

#print axioms open_of_test
end WildPartialCuts
