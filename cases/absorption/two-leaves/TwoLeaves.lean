import AbsorbEdge

namespace WildExact.Absorption.TwoLeaves
open Finset WildDeletion RootContraction

variable {n : Nat}

def attach (w : Lines n) (x y u v : Fin n) := repair (repair w x u) y v

theorem legal {w : Lines n} (h : Legal w) (x y u v : Fin n) :
    Legal (attach w x y u v) := repair_legal (repair_legal h _ _) _ _

theorem size (w : Lines n) (x y u v : Fin n) : (attach w x y u v).card ≤ w.card+2 := by
  have a := repair_size w x u
  have b := repair_size (repair w x u) y v
  unfold attach
  omega

def Covers (E : Fin n → Fin n → Prop) (x y u v : Fin n) :=
  ∀ z, Walk E x z ∨ Walk E y z ∨ Walk E u z ∨ Walk E v z
def Meets (E : Fin n → Fin n → Prop) (x y u v : Fin n) :=
  Walk E x y ∨ Walk E x v ∨ Walk E u y ∨ Walk E u v

private theorem reverse {g : Coloring n n} {w : Lines n} {c a b}
    (h : Walk (Joined g w c) a b) : Walk (Joined g w c) b a :=
  backwards (joined_symm g) h

/-- The two new edges join all four endpoints precisely when the two pairs
    already meet in some old component. Every other vertex must reach one
    of those endpoints in the old graph. -/
theorem orientation (g : Coloring n n) (w : Lines n) (c x y u v : Fin n) :
    Connected (Joined g (attach w x y u v) c) ↔
      Covers (Joined g w c) x y u v ∧ Meets (Joined g w c) x y u v := by
  let E := Joined g w c
  let D := Joined g (attach w x y u v) c
  have lift {a b} (h : Walk E a b) : Walk D a b := lift_walk (lift_walk h)
  have xu : Walk D x u := lift_walk (link g w c x u)
  have yv : Walk D y v := link g _ c y v
  constructor
  · intro win
    have through {a b} (p : Walk D a b) (P : Fin n → Prop) (start : P a)
        (old : ∀ l k, E l k → P l → P k)
        (xuP : P x ↔ P u) (yvP : P y ↔ P v) : P b := by
      induction p with
      | stay => exact start
      | step p e ih =>
        have prev := ih
        rcases e with h | h
        · rcases repair_touch h with old' | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · rcases repair_touch old' with old'' | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact old _ _ (Or.inl old'') prev
            · exact xuP.mp prev
            · exact xuP.mpr prev
          · exact yvP.mp prev
          · exact yvP.mpr prev
        · exact old _ _ (Or.inr h) prev
    constructor
    · intro z
      apply through (win x z) (fun z => Walk E x z ∨ Walk E y z ∨ Walk E u z ∨ Walk E v z) (Or.inl (.stay _))
      · intro i j e h
        rcases h with h|h|h|h
        · exact Or.inl (.step h e)
        · exact Or.inr (Or.inl (.step h e))
        · exact Or.inr (Or.inr (Or.inl (.step h e)))
        · exact Or.inr (Or.inr (Or.inr (.step h e)))
      · exact ⟨fun _ => Or.inr (Or.inr (Or.inl (.stay _))),fun _ => Or.inl (.stay _)⟩
      · exact ⟨fun _ => Or.inr (Or.inr (Or.inr (.stay _))),fun _ => Or.inr (Or.inl (.stay _))⟩
    · apply Classical.byContradiction
      intro h
      change ¬(Walk E x y ∨ Walk E x v ∨ Walk E u y ∨ Walk E u v) at h
      push_neg at h
      let P := fun z => Walk E x z ∨ Walk E u z
      have done := through (win x y) P (Or.inl (.stay _))
        (fun i j e a => a.imp (fun z => .step z e) (fun z => .step z e))
        ⟨fun _ => Or.inr (.stay _),fun _ => Or.inl (.stay _)⟩
        ⟨fun a => False.elim (a.elim h.1 h.2.2.1),fun a => False.elim (a.elim h.2.1 h.2.2.2)⟩
      exact done.elim h.1 h.2.2.1
  · rintro ⟨cover,h⟩
    have xy : Walk D x y := by
      rcases h with h|h|h|h
      · exact lift h
      · exact (lift h).join (reverse yv)
      · exact xu.join (lift h)
      · exact (xu.join (lift h)).join (reverse yv)
    have all (z) : Walk D x z := by
      rcases cover z with h|h|h|h
      · exact lift h
      · exact xy.join (lift h)
      · exact xu.join (lift h)
      · exact (xy.join yv).join (lift h)
    exact fun i j => (reverse (all i)).join (all j)

/-- Once four endpoints cover a color with at most three components, at
    least one of the two possible assignments of leaves connects it. -/
theorem either_orientation (g : Coloring n n) (w : Lines n) (c x y u v : Fin n)
    (few : (pieces g w c).card≤3) (h : Covers (Joined g w c) x y u v) :
    Connected (Joined g (attach w x y u v) c) ∨ Connected (Joined g (attach w x y v u) c) := by
  classical
  have swap : Covers (Joined g w c) x y v u := by
    intro z
    rcases h z with a|a|a|a <;> tauto
  by_contra! neither
  have a : ¬Meets (Joined g w c) x y u v := fun m => neither.1 ((orientation g w c x y u v).mpr ⟨h,m⟩)
  have b : ¬Meets (Joined g w c) x y v u := fun m => neither.2 ((orientation g w c x y v u).mpr ⟨swap,m⟩)
  unfold Meets at a b
  push_neg at a b
  let f := piece g w c
  have distinct {i j} (q : ¬Walk (Joined g w c) i j) : f i ≠ f j := fun e => q (piece_eq.mp e)
  have sub : {f x,f y,f u,f v} ⊆ pieces g w c := by
    intro S hs
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> exact mem_image_of_mem _ (mem_univ _)
  have xu := distinct b.2.1
  have xy := distinct a.1
  have xv := distinct a.2.1
  have yu := (distinct a.2.2.1).symm
  have yv := (distinct b.2.2.1).symm
  have uv := distinct a.2.2.2
  have k := card_le_card sub
  simp [card_insert_of_not_mem,xy,xu,xv,yu,yv,uv] at k
  omega

#print axioms either_orientation
end WildExact.Absorption.TwoLeaves
