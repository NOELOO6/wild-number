import SocketTransfers

namespace WildSieve.DistinctTransfers

/-- The pair count increases in all four arguments, including when the two
nonbridge subcounts are only upper bounds. -/
theorem union_bound_mono {l r x y L R X Y : ℕ}
    (hx : x ≤ l) (hy : y ≤ r) (hX : X ≤ L) (hY : Y ≤ R)
    (hl : l ≤ L) (hr : r ≤ R) (hxx : x ≤ X) (hyy : y ≤ Y) :
    l*r - (l-x)*(r-y) ≤ L*R - (L-X)*(R-Y) := by
  rw [SocketTransfers.working_pairs l r x y hx hy, SocketTransfers.working_pairs L R X Y hX hY]
  have step : x*r + (l-x)*y ≤ x*R + (L-x)*Y :=
    Nat.add_le_add (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul (Nat.sub_le_sub_right hl x) hyy)
  have sum : (L-x) = (L-X) + (X-x) := by omega
  have sumX : X = x + (X-x) := by omega
  calc
    _ ≤ _ := step
    _ = x*R + (L-X)*Y + (X-x)*Y := by rw [sum, Nat.add_mul, Nat.add_assoc]
    _ ≤ x*R + (L-X)*Y + (X-x)*R := Nat.add_le_add_left (Nat.mul_le_mul_left _ hY) _
    _ = X*R + (L-X)*Y := by
      have hmul := congrArg (fun t : ℕ => t*R) sumX
      simp only [Nat.add_mul] at hmul
      omega

theorem eleven_redraw_transfer_budget :
    1000000*13171954000697586661569594458628906 <
      159600*82770152540669787020023960873484375 := by decide

theorem twelve_redraw_transfer_budget :
    1000000*2041028008736896367742978276068384639602239 <
      147600*13875756288399592397422924409249152000000000 := by decide

theorem thirteen_redraw_transfer_budget :
    1000000*14237915786616719490871444352066929057224776739 <
      146960*96896966948210602286713527600790941824000000000 := by decide

#print axioms thirteen_redraw_transfer_budget
#print axioms union_bound_mono
#print axioms twelve_redraw_transfer_budget
end WildSieve.DistinctTransfers
