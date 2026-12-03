import FixedVertexBound

namespace WildExact.FixedVertices
open Finset

variable {n : Nat} {g : Coloring (n+1) n}
variable {p r : Equiv.Perm (Fin (n+1))} {q s : Equiv.Perm (Fin n)}

theorem one_fixed_color (hp : respects g p q) (two : (fixedSet p).card=2) :
    ∃ c, fixedSet q = {c} := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (fixedSet p).card by omega)
  have count := fixed_colors g p q hp hv
  exact Finset.card_eq_one.mp (by omega)

/-- A two-fixed involution agrees with its unique fixed color off its two fixed points. -/
theorem moving_edge_of_one_color (hp : respects g p q) (inv : Function.Involutive p)
    {c : Fin n} (unique : fixedSet q={c}) {x : Fin (n+1)} (moved : p x≠x) :
    p x=mate g c x := by
  have fix : q (g.paint x (p x)) = g.paint x (p x) := by
    rw [← hp _ _ moved.symm,inv x,g.symm]
  have edgeColor : g.paint x (p x)=c := by
    have h := (mem_fixedSet _ _).mpr fix
    rwa [unique,mem_singleton] at h
  exact g.proper x _ _ moved.symm (mate_spec g c x).1 (edgeColor.trans (mate_spec g c x).2.symm)

theorem color_commutation (hp : respects g p q) (hr : respects g r s)
    (comm : ∀ x, p (r x)=r (p x)) (c : Fin n) : q (s c)=s (q c) := by
  let x : Fin (n+1) := 0
  let y := mate g c x
  obtain ⟨ne,h⟩ := mate_spec g c x
  change g.paint x y=c at h
  rw [←h,← hr _ _ ne,← hp _ _ (r.injective.ne ne),comm,comm,
    hr _ _ (p.injective.ne ne), hp _ _ ne]

/-- Above eight vertices a commuting family contains at most one involution
with exactly two fixed vertices. The numerical census of three Klein actions
also follows immediately from this assertion. -/
theorem commuting_two_fixed_unique (size : 8<n+1)
    (hp : respects g p q) (hr : respects g r s)
    (ip : Function.Involutive p) (ir : Function.Involutive r)
    (ptwo : (fixedSet p).card=2) (rtwo : (fixedSet r).card=2)
    (comm : ∀ x, p (r x)=r (p x)) : p=r := by
  classical
  obtain ⟨c,pc⟩ := one_fixed_color hp ptwo
  obtain ⟨d,rd⟩ := one_fixed_color hr rtwo
  have qc : q c=c := (mem_fixedSet _ _).mp (by rw [pc]; simp)
  have sc : s c=c := by
    have h : q (s c)=s c := (color_commutation hp hr comm c).trans (congrArg s qc)
    have hh := (mem_fixedSet _ _).mpr h
    rwa [pc,mem_singleton] at hh
  have cd : c=d := by
    have h := (mem_fixedSet _ _).mpr sc
    rwa [rd,mem_singleton] at h
  subst d
  let t := r.trans p
  let u := s.trans q
  have rt : respects g t u := by
    intro a b ne
    change g.paint (p (r a)) (p (r b))=q (s (g.paint a b))
    rw [hp _ _ (r.injective.ne ne),hr _ _ ne]
  have incl : (fixedSet p ∪ fixedSet r)ᶜ ⊆ fixedSet t := by
    intro x hx
    have hn := Finset.mem_compl.mp hx
    have hx1 : p x≠x := fun h => hn (mem_union_left _ ((mem_fixedSet _ _).mpr h))
    have hx2 : r x≠x := fun h => hn (mem_union_right _ ((mem_fixedSet _ _).mpr h))
    have eq := (moving_edge_of_one_color hr ir rd hx2).trans
      (moving_edge_of_one_color hp ip pc hx1).symm
    apply (mem_fixedSet _ _).mpr
    change p (r x)=x
    rw [eq,ip x]
  have bound := Finset.card_le_card incl
  rw [Finset.card_compl,Fintype.card_fin] at bound
  have upper := Finset.card_union_le (fixedSet p) (fixedSet r)
  rw [ptwo,rtwo] at upper
  apply Equiv.ext
  intro x
  by_contra ne
  have mt : t x≠x := by
    intro h
    change p (r x)=x at h
    exact ne ((ip (r x)).symm.trans (congrArg p h)).symm
  have cap := twice_fixed_le g t u rt ⟨x,mt⟩
  omega

#print axioms commuting_two_fixed_unique
end WildExact.FixedVertices
