import MatchingModel
import MatchingCuts

namespace WildExact.FixedVertices
open Finset

variable {n : Nat} (g : Coloring (n+1) n) (p : Equiv.Perm (Fin (n+1))) (q : Equiv.Perm (Fin n))
def respects := ∀ a b, a ≠ b → g.paint (p a) (p b) = q (g.paint a b)

def fixedSet {k : Nat} (f : Equiv.Perm (Fin k)) := univ.filter fun x => f x=x

@[simp] theorem mem_fixedSet {k : Nat} (f : Equiv.Perm (Fin k)) (x : Fin k) :
    x ∈ fixedSet f ↔ f x=x := by simp [fixedSet]

theorem move_mate (symm : respects g p q) (c : Fin n) (x : Fin (n+1)) :
    p (mate g c x) = mate g (q c) (p x) := by
  obtain ⟨ne,eq⟩ := mate_spec g c x
  apply g.proper (p x) _ _ (p.injective.ne ne) (mate_spec g (q c) (p x)).1
  rw [symm x _ ne, eq, (mate_spec g (q c) (p x)).2]

theorem fixed_mate_iff (symm : respects g p q) {x : Fin (n+1)} (hx : x ∈ fixedSet p)
    (c : Fin n) : mate g c x ∈ fixedSet p ↔ c ∈ fixedSet q := by
  obtain h := (mem_fixedSet _ _).mp hx
  rw [mem_fixedSet,move_mate g p q symm,h,mem_fixedSet]
  constructor
  · intro m
    calc q c = g.paint x (mate g (q c) x) := (mate_spec g _ _).2.symm
         _ = c := m ▸ (mate_spec g c x).2
  · intro fixed
    rw [fixed]

/-- Viewed at a fixed vertex, each fixed color pairs it with a different
fixed vertex, and every other fixed vertex is obtained in this way. -/
theorem fixed_colors (symm : respects g p q) {x : Fin (n+1)} (hx : x ∈ fixedSet p) :
    (fixedSet q).card+1=(fixedSet p).card := by
  classical
  have im : (fixedSet q).image (fun c => mate g c x) = (fixedSet p).erase x := by
    ext y
    constructor
    · rintro hy
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨(mate_spec g c x).1.symm,(fixed_mate_iff g p q symm hx c).mpr hc⟩
    · intro hy
      obtain ⟨ne,fy⟩ := mem_erase.mp hy
      let c := g.paint x y
      have m : mate g c x = y :=
        g.proper x _ y (mate_spec g c x).1 ne.symm (mate_spec g c x).2
      exact mem_image.mpr ⟨c,(fixed_mate_iff g p q symm hx c).mp (m ▸ fy),m⟩
  have inj : Function.Injective (fun c => mate g c x) := by
    intro a b h
    change mate g a x = mate g b x at h
    exact (mate_spec g a x).2.symm.trans ((congrArg (g.paint x) h).trans (mate_spec g b x).2)
  have eq := congrArg Finset.card im
  rw [card_image_of_injective _ inj, card_erase_of_mem hx] at eq
  have pos := card_pos.mpr ⟨x,hx⟩
  omega

/-- Removing the two ends of a fixed edge leaves a closed subset of the
fixed vertices in the color of the edge. -/
theorem fixed_erase_pair (symm : respects g p q) {x y : Fin (n+1)}
    (hx : x ∈ fixedSet p) (hy : y ∈ fixedSet p) (ne : x ≠ y) :
    WildSieve.Closed (mate g (g.paint x y)) (((fixedSet p).erase x).erase y) := by
  let c := g.paint x y
  have xy : mate g c x = y :=
    g.proper x _ y (mate_spec g c x).1 ne (mate_spec g c x).2
  have yx : mate g c y = x := xy ▸ mate_involutive g c x
  have fc : c ∈ fixedSet q := (fixed_mate_iff g p q symm hx c).mp (xy ▸ hy)
  intro v hv
  obtain ⟨ny,rest⟩ := mem_erase.mp hv
  obtain ⟨nx,fv⟩ := mem_erase.mp rest
  apply mem_erase.mpr
  refine ⟨(fun h => nx ((mate_involutive g c).injective (h.trans xy.symm))),?_⟩
  apply mem_erase.mpr
  exact ⟨fun h => ny ((mate_involutive g c).injective (h.trans yx.symm)),
    (fixed_mate_iff g p q symm fv c).mpr fc⟩

/-- With at least two fixed vertices there is a fixed color, whose perfect
matching partitions the fixed set into pairs. -/
theorem fixed_parity (symm : respects g p q) (two : 2 ≤ (fixedSet p).card) :
    (fixedSet p).card%2 = 0 := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (fixedSet p).card by omega)
  have count := fixed_colors g p q symm hx
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (fixedSet q).card by omega)
  have cl : WildSieve.Closed (mate g c) (fixedSet p) :=
    fun _ h => (fixed_mate_iff g p q symm h c).mpr hc
  have even := WildSieve.closed_size (mate_involutive g c) (fun v => (mate_spec g c v).1) cl
  omega

private theorem moved_to_compl (symm : respects g p q) {c : Fin n} (hc : c ∉ fixedSet q) :
    (fixedSet p).image (mate g c) ⊆ (fixedSet p)ᶜ := by
  intro y hy
  obtain ⟨x,fx,rfl⟩ := mem_image.mp hy
  exact mem_compl.mpr (fun h => hc ((fixed_mate_iff g p q symm fx c).mp h))

/-- A nonidentity vertex symmetry of a minimum proper coloring fixes at most half
the vertices, even when it permutes the colors. -/
theorem twice_fixed_le (symm : respects g p q) (moved : ∃ y, p y ≠ y) :
    2*(fixedSet p).card ≤ n+1 := by
  classical
  by_cases h : (fixedSet p).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := moved
    have ne : x ≠ y := by rintro rfl; exact hy ((mem_fixedSet _ _).mp hx)
    let c := g.paint x y
    have m : mate g c x=y := g.proper x _ y (mate_spec g c x).1 ne (mate_spec g c x).2
    have hc : c ∉ fixedSet q := by
      intro hc
      have z := (fixed_mate_iff g p q symm hx c).mpr hc
      rw [m,mem_fixedSet] at z
      exact hy z
    have bound := card_le_card (moved_to_compl g p q symm hc)
    rw [card_image_of_injective _ (mate_involutive g c).injective,card_compl,Fintype.card_fin] at bound
    have cap := card_le_univ (fixedSet p)
    simp only [Fintype.card_fin] at cap
    omega
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

/-- At equality, every color either preserves the two halves or exchanges them. -/
theorem invariant_halves (symm : respects g p q) (half : 2*(fixedSet p).card=n+1) (c : Fin n) :
    (fixedSet p).image (mate g c) = fixedSet p ∨
    (fixedSet p).image (mate g c) = (fixedSet p)ᶜ := by
  classical
  have eq := card_image_of_injective (fixedSet p) (mate_involutive g c).injective
  by_cases hc : c ∈ fixedSet q
  · left
    apply eq_of_subset_of_card_le _ eq.ge
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (fixed_mate_iff g p q symm hx c).mpr hc
  · right
    apply eq_of_subset_of_card_le (moved_to_compl g p q symm hc)
    rw [eq,card_compl,Fintype.card_fin]
    omega

theorem fixed_sixteen (G : Coloring 16 15) (p : Equiv.Perm (Fin 16)) (q : Equiv.Perm (Fin 15))
    (symm : respects G p q) (atRoot : p (Fin.last 15) = Fin.last 15) (moved : ∃ y,p y ≠ y) :
    (fixedSet p).card ∈ ([1,2,4,6,8] : List Nat) := by
  have root := (mem_fixedSet p _).mpr atRoot
  have pos := card_pos.mpr ⟨_,root⟩
  have bound := twice_fixed_le G p q symm moved
  have parity := fixed_parity G p q symm
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem rotating_triples (G : Coloring 16 15) (p : Equiv.Perm (Fin 16)) (q : Equiv.Perm (Fin 15))
    (symm : respects G p q) (atRoot : p (Fin.last 15) = Fin.last 15) (moved : ∃ y,p y ≠ y)
    (k : Nat) (orbits : (fixedSet p).card+3*k=16) : k=4 ∨ k=5 := by
  have h := fixed_sixteen G p q symm atRoot moved
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

#print axioms fixed_erase_pair
#print axioms fixed_parity
#print axioms rotating_triples
#print axioms fixed_colors
#print axioms twice_fixed_le
#print axioms invariant_halves
end WildExact.FixedVertices
