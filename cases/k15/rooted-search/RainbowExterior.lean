import PartnerCounts

namespace WildPartners
open Finset WildSieve
variable {V C : Type} [Fintype V] [LinearOrder V] [Fintype C]

/-- Every color occurs on one of the fifteen edges of a rainbow six,
so four spokes and three completely exterior matching edges remain. -/
theorem rainbow_exterior_counts (F : Factor V C) (points : Fintype.card V = 16)
    (colors : Fintype.card C = 15) (B : Finset V) (bs : B.card = 6)
    (rain : Rainbow F B) (c : C) :
    Inside F c B = 1 ∧ (partners F B c).card = 4 ∧
    (paired (F.f c) Bᶜ).card = 6 ∧ Inside F c Bᶜ = 3 := by
  classical
  have total := sum_inside F B
  rw [bs,show Nat.choose 6 2 = 15 by decide] at total
  have rest : ∑ j ∈ univ.erase c, Inside F j B ≤ ∑ _j ∈ univ.erase c, 1 :=
    sum_le_sum (fun j _ => rain j)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,colors] at rest
  have all := sum_erase_add (univ : Finset C) (Inside F · B) (mem_univ c)
  change (∑ j ∈ univ.erase c, Inside F j B) + Inside F c B = ∑ j, Inside F j B at all
  change (∑ j ∈ univ.erase c, Inside F j B) ≤ 14 at rest
  have cap := rain c
  have inner : Inside F c B = 1 := by omega
  have num := count F B c
  rw [bs,inner] at num
  have out := free_pair_size (F.invol c) (F.moving c) B
  change 2*Inside F c Bᶜ = Bᶜ.card - (B.card-2*Inside F c B) at out
  rw [card_compl,points,bs,inner] at out
  have pair := paired_size (F.invol c) (F.moving c) Bᶜ
  change _ = 2*Inside F c Bᶜ at pair
  exact ⟨inner,num,by omega,by omega⟩

omit [Fintype C] in
/-- Every edge on the exterior is assigned to a unique color. Its two
ends lie in the six-vertex exterior support of that color. -/
theorem exterior_pair_color (F : Factor V C) (B : Finset V) {a b : V}
    (ha : a ∈ Bᶜ) (hb : b ∈ Bᶜ) (ne : a ≠ b) :
    ∃! c, a ∈ paired (F.f c) Bᶜ ∧ b ∈ paired (F.f c) Bᶜ ∧ F.f c a = b := by
  obtain ⟨c,hc⟩ := F.edge a b ne
  have hb' : F.f c b = a := hc ▸ F.invol c a
  exact ⟨c,⟨mem_filter.mpr ⟨ha,hc.symm ▸ hb⟩,mem_filter.mpr ⟨hb,hb'.symm ▸ ha⟩,hc⟩,
    fun d hd => F.unique a (hd.2.2.trans hc.symm)⟩

#print axioms rainbow_exterior_counts
#print axioms exterior_pair_color
end WildPartners
