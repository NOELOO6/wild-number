import SixSetSpoilage

namespace WildNumber.SixSetFacets
open Finset WildNumber.ManySquares WildNumber.SquareColorings
set_option maxRecDepth 16384

/-- Nonnegative coefficients keep the six-set inequalities valid over naturals. -/
structure Plane where
  h : Nat
  d : Nat
  c : Nat
  f : Nat
  rightD : Nat
  rightC : Nat
  deriving DecidableEq

def planes : List Plane := [
  ⟨1,0,0,8,0,0⟩, ⟨1,6,0,4,0,6⟩, ⟨1,0,4,2,12,0⟩,
  ⟨1,0,6,2,15,0⟩, ⟨4,3,0,23,0,3⟩, ⟨5,0,12,22,30,0⟩,
  ⟨7,0,0,38,6,0⟩, ⟨5,0,0,14,24,0⟩, ⟨1,0,0,2,8,0⟩]

def Fits (p : Plane) (h d c f : Nat) : Prop :=
  p.h*h+p.d*d+p.c*c ≤ p.f*f+p.rightD*d+p.rightC*c

private theorem local_planes {t a u : Nat} (positive : 1≤t) (space : a+3*t≤15) (spoiled : a≤2*u) :
    ∀ p ∈ planes, Fits p (t*a) (t-1) (t.choose 2) u := by
  have limits : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  intro p hp
  simp only [planes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases limits with rfl|rfl|rfl|rfl|rfl <;> norm_num [Fits,Nat.choose] at * <;> omega

/-- The same nine inequalities hold on every chosen subfamily of ordinary
six-sets of an arbitrary minimum coloring, including the sets outside a region. -/
theorem regional (g : G) (r : V) (family : Sets)
    (eligible : ∀ s ∈ family, s.card=6 ∧ r ∉ s ∧ (closingColors g s).Nonempty)
    {p : Plane} (hp : p ∈ planes) :
    let t := fun s => (closingColors g s).card
    let a := fun s => (intrinsicTriples g r s).card
    Fits p (∑ s ∈ family, t s*a s) (∑ s ∈ family, (t s-1))
      (∑ s ∈ family, (t s).choose 2) (∑ s ∈ family, (spoiledDivisions g r s).card) := by
  have atSet (s) (hs : s ∈ family) := by
    obtain ⟨size,ordinary,nonempty⟩ := eligible s hs
    have cap := sixset_root_capacity g r s size ordinary
    rw [← intrinsic_card] at cap
    exact local_planes (card_pos.mpr nonempty) cap (two_halves g r s) p hp
  dsimp only
  unfold Fits at *
  simpa only [mul_sum,sum_add_distrib] using sum_le_sum atSet

#print axioms regional
end WildNumber.SixSetFacets
