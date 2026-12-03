import RootedRainbow
namespace WildRootedFive
open Finset WildExact WildSieve

private theorem root_count : ∀ r : V₁₆,(through r).card=1365 := by native_decide

/-- Each vertex of an arbitrary minimum proper coloring of K16 belongs to a
    five-set all of whose ten edges have distinct colors. -/
theorem rainbow_five (g : Coloring 16 15) (r : V₁₆) :
    ∃ B : Finset V₁₆, r ∈ B ∧ B.card=5 ∧ Rainbow (coloringFactor g) B := by
  classical
  let D (s : Finset V₁₆) := (doubles g s).card
  let N (k : Nat) := ((through r).filter (fun s => D s = k)).card
  have bound (s : Finset V₁₆) (h : s ∈ through r) : D s ∈ range 6 := by
    exact mem_range.mpr (Nat.lt_succ_of_le (at_most_five g s (mem_powersetCard.mp (mem_filter.mp h).1).2))
  have group (f : Nat → Nat) : ∑ s ∈ through r, f (D s) =
      ∑ i ∈ range 6, N i * f i := by
    have := sum_fiberwise_of_maps_to' bound f
    simpa [N] using this.symm
  have h₀ := group (fun _ => 1)
  have h₁ := group id
  have h₂ := group (fun k => k*k-k)
  have total := total_doubles g r
  have paired := pair_doubles g r
  simp only [offDiag_card] at paired
  change 1050 ≤ ∑ s ∈ through r, (D s * D s - D s) at paired
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,root_count,sum_range_succ,sum_range_zero,
    Nat.zero_add] at h₀
  simp only [id_eq,sum_range_succ,sum_range_zero,Nat.zero_add,Nat.mul_zero,Nat.mul_one] at h₁
  simp only [sum_range_succ,sum_range_zero,Nat.zero_add] at h₂
  change ∑ s ∈ through r, D s = 1575 at total
  have pos : 0 < N 0 := by omega
  obtain ⟨s,hs⟩ := Finset.card_pos.mp pos
  obtain ⟨mem,zero⟩ := Finset.mem_filter.mp hs
  obtain ⟨sz,hr⟩ := Finset.mem_filter.mp mem
  refine ⟨s,hr,(mem_powersetCard.mp sz).2,fun c => ?_⟩
  have empty : doubles g s = ∅ := card_eq_zero.mp zero
  have noc : c ∉ doubles g s := by simp [empty]
  have small : ¬ 2 ≤ Inside (coloringFactor g) c s := fun h => noc ((doubled_iff g s c).mpr h)
  omega

#print axioms rainbow_five
end WildRootedFive
