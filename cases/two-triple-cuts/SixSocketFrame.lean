import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Contrapose

namespace WildSixSocket

private theorem bool_third (a b c : Bool) (ab : a ≠ b) (bc : b ≠ c) : a = c := by
  revert ab bc a b c
  decide

/-- A cut is constant on the components left after opening the two blocks
and on the two pieces into which the six sockets are reassembled. -/
def Compatible {V I : Type*} (r : Setoid V) (port : I → V) (side : I → Bool)
    (cut : V → Bool) : Prop :=
  (∀ x y, r.r x y → cut x = cut y) ∧
  (∀ i j, side i = side j → cut (port i) = cut (port j))

theorem connected_iff_socket_crossing {V I : Type*} (r : Setoid V)
    (port : I → V) (side : I → Bool) (anchor : V → I)
    (touch : ∀ x, r.r x (port (anchor x)))
    (nonconstant : ∃ i j, side i ≠ side j) :
    (∀ cut, Compatible r port side cut → ∀ x y, cut x = cut y) ↔
    ∃ i j, r.r (port i) (port j) ∧ side i ≠ side j := by
  classical
  constructor
  · contrapose!
    intro h
    have same (i j : I) (eqv : r.r (port i) (port j)) : side i = side j := h i j eqv
    let cut (x : V) := side (anchor x)
    have socket (i : I) : cut (port i) = side i :=
      same _ _ (r.symm (touch (port i)))
    have comp : Compatible r port side cut := by
      refine ⟨?_, ?_⟩
      · intro x y eqv
        exact same _ _ (r.trans (r.symm (touch x)) (r.trans eqv (touch y)))
      · intro i j eq
        rw [socket, socket, eq]
    obtain ⟨i,j,hij⟩ := nonconstant
    exact ⟨cut,comp,port i,port j,fun eq => hij ((socket i).symm.trans (eq.trans (socket j)))⟩
  · rintro ⟨i,j,edge,cross⟩ cut ⟨hrel,hsides⟩ x y
    have bridge := hrel _ _ edge
    have orbit (a : I) : cut (port a) = cut (port i) := by
      by_cases first : side a = side i
      · exact hsides _ _ first
      · have second := bool_third _ _ _ first cross
        exact (hsides _ _ second).trans bridge.symm
    exact (hrel _ _ (touch x)).trans ((orbit _).trans
      ((orbit _).symm.trans (hrel _ _ (touch y)).symm))

/-- Count three-socket unions of classes before identifying complementary cuts. -/
def tripleUnions (ones twos threes : Nat) : Nat :=
  Nat.choose ones 3 + ones * twos + threes

/-- Classes of sizes at least four use either zero or at least four sockets. -/
theorem possible_forbidden_sizes (ones twos threes : Fin 7)
    (fits : ones.val + 2 * twos.val + 3 * threes.val ≤ 6)
    (others : let rest := 6 - (ones.val + 2 * twos.val + 3 * threes.val)
              rest = 0 ∨ 4 ≤ rest) :
    tripleUnions ones.val twos.val threes.val ∈ ([0,2,4,8,20] : List Nat) := by
  revert others fits ones twos threes
  decide

/-- Exchange the endpoints of one selected edge on each of two connected
components. If one selected edge has an alternative connection in the
unchanged graph, every cut of the new graph is constant. -/
theorem swap_repairs_with_bypass {V : Type*} (core : V → V → Prop)
    (oldSide : V → Bool) (a b c d : V) (apart : oldSide a ≠ oldSide c)
    (oldConnected : ∀ cut : V → Bool, (∀ x y, core x y → cut x = cut y) →
      cut a = cut b → cut c = cut d →
      ∀ x y, oldSide x = oldSide y → cut x = cut y)
    (bypass : ∀ cut : V → Bool, (∀ x y, core x y → cut x = cut y) → cut a = cut b)
    (cut : V → Bool) (unchanged : ∀ x y, core x y → cut x = cut y)
    (ad : cut a = cut d) (cb : cut c = cut b) : ∀ x y, cut x = cut y := by
  have ab := bypass cut unchanged
  have ac := ab.trans cb.symm
  have cd := ac.symm.trans ad
  have old := oldConnected cut unchanged ab cd
  have key (x : V) : cut x = cut a := by
    by_cases h : oldSide x = oldSide a
    · exact old x a h
    · have eq := bool_third _ _ _ h apart
      exact (old x c eq).trans ac.symm
  exact fun x y => (key x).trans (key y).symm

/-- At a triple in a two-block component, the unique crossing edge forces
the other two sockets to be matched to each other. -/
theorem other_two_match {V : Type*} [DecidableEq V] (f : V → V)
    (inv : Function.Involutive f) (move : ∀ x, f x ≠ x)
    (u v w : V) (hu : f u ∉ ({u,v,w} : Finset V))
    (hv : f v ∈ ({u,v,w} : Finset V)) : f v = w := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with eq | eq | eq
  · have h : f u = v := (congrArg f eq).symm.trans (inv v)
    exact False.elim (hu (by simp [h]))
  · exact False.elim (move v eq)
  · exact eq

/-- If an old failed color survives an exchange, one of the two small
two-block components contributes a unique crossing edge. There are at
most two such colors across both marked triples. -/
theorem persistent_card_le_two {V D : Type*} [DecidableEq V] [DecidableEq D]
    (f : D → V → V) (inv : ∀ d, Function.Involutive (f d))
    (move : ∀ d x, f d x ≠ x) (color : V → V → D)
    (edgeColor : ∀ d v w, f d v = w → color v w = d)
    (u v w x y z : V) (persistent : Finset D)
    (anchored : ∀ d ∈ persistent,
      (f d u ∉ ({u,v,w} : Finset V) ∧ f d v ∈ ({u,v,w} : Finset V)) ∨
      (f d x ∉ ({x,y,z} : Finset V) ∧ f d y ∈ ({x,y,z} : Finset V))) :
    persistent.card ≤ 2 := by
  have sub : persistent ⊆ {color v w, color y z} := by
    intro d hd
    rcases anchored d hd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have eq := other_two_match _ (inv d) (move d) _ _ _ h₁ h₂
      simp [← edgeColor d v w eq]
    · have eq := other_two_match _ (inv d) (move d) _ _ _ h₁ h₂
      simp [← edgeColor d y z eq]
  exact (Finset.card_le_card sub).trans (Finset.card_le_two)

/-- In a row with zero, one or three persistent positions, the known
inverse leaves a second position with no persistent row color. -/
private theorem other_free (p : Fin 3 → Bool) (i : Fin 3) (hi : p i = false)
    (h : ((Finset.univ : Finset (Fin 3)).filter (fun j => p j = true)).card ≠ 2) :
    ∃ j, j ≠ i ∧ p j = false := by
  revert h hi p i
  decide

/-- There is a noninverse exchange in the inverse row with no persistent
color from the first triple, and one in the inverse column with none from
the second. These exchanges are distinct. -/
theorem alternatives_at_inverse (row col : Fin 3 → Fin 3 → Bool) (i j : Fin 3)
    (ri : row i j = false) (cj : col i j = false)
    (rsize : ((Finset.univ : Finset (Fin 3)).filter (fun k => row i k = true)).card ≠ 2)
    (csize : ((Finset.univ : Finset (Fin 3)).filter (fun k => col k j = true)).card ≠ 2) :
    ∃ k l, k ≠ j ∧ l ≠ i ∧ row i k = false ∧ col l j = false ∧
      ((i,k) : Fin 3 × Fin 3) ≠ (l,j) := by
  obtain ⟨k,hk,hr⟩ := other_free (row i) j ri rsize
  obtain ⟨l,hl,hc⟩ := other_free (fun k => col k j) i cj csize
  exact ⟨k,l,hk,hl,hr,hc,fun eq => hk (congrArg Prod.snd eq)⟩

/-- Four forbidden splits force exactly one paired class and four singles. -/
theorem four_forbidden_shape (ones twos threes : Fin 7)
    (fits : ones.val + 2 * twos.val + 3 * threes.val ≤ 6)
    (eight : tripleUnions ones.val twos.val threes.val = 8) :
    ones.val = 4 ∧ twos.val = 1 ∧ threes.val = 0 := by
  revert eight fits ones twos threes
  decide

/-- If the initially failed color forbids at most two entries or separates
a single paired class, one of the two noninverse alternatives keeps it
connected. The current split is already connected in that color. -/
theorem one_alternative_avoids_original (bad : Finset (Fin 3 × Fin 3))
    (i j k l : Fin 3) (inverse : (i,j) ∈ bad) (hk : k ≠ j) (hl : l ≠ i)
    (spectrum : bad.card ≤ 2 ∨ ∃ a b, ∀ u v, (u,v) ∈ bad ↔
      (u = a ∧ v ≠ b) ∨ (u ≠ a ∧ v = b)) :
    (i,k) ∉ bad ∨ (l,j) ∉ bad := by
  rcases spectrum with small | ⟨a,b,frame⟩
  · by_contra! h
    have sub : ({(i,j),(i,k),(l,j)} : Finset (Fin 3 × Fin 3)) ⊆ bad := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact inverse
      · exact h.1
      · exact h.2
    have card := (Finset.card_le_card sub).trans small
    simp [hk,hl,Ne.symm hk,Ne.symm hl] at card
  · rcases (frame _ _).mp inverse with ⟨rfl,jb⟩ | ⟨ia,rfl⟩
    · exact Or.inr (by simp [frame,hl,jb])
    · exact Or.inl (by simp [frame,hk,ia])

#print axioms connected_iff_socket_crossing
#print axioms possible_forbidden_sizes
#print axioms swap_repairs_with_bypass
#print axioms other_two_match
#print axioms persistent_card_le_two
#print axioms alternatives_at_inverse
#print axioms four_forbidden_shape
#print axioms one_alternative_avoids_original

end WildSixSocket
