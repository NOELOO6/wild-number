import DestinationRepairs

namespace WildSieve.SocketTransfers

/-- On the two connected shores a swap repairs precisely when at least one of
the two marked matching edges survives deletion without disconnecting its shore.
Splitting into the cases where the left edge is nonbridge or bridge counts once. -/
theorem working_pairs (left right leftWorks rightWorks : ℕ)
    (hl : leftWorks ≤ left) (hr : rightWorks ≤ right) :
    left*right - (left-leftWorks)*(right-rightWorks) =
      leftWorks*right + (left-leftWorks)*rightWorks := by
  have a := Nat.sub_add_cancel hl
  have b := Nat.sub_add_cancel hr
  have t : left * right = (left-leftWorks)*(right-rightWorks) +
      (leftWorks*right+(left-leftWorks)*rightWorks) := by
    calc
      left*right = (left-leftWorks)*right + leftWorks*right := by
        rw [← Nat.add_mul, a]
      _ = _ := by
        rw [Nat.add_left_comm, ← Nat.mul_add, b, Nat.add_comm]
  omega

theorem eleven : 1000000 * 69644007956391105047579884596022128 <
    64800 * 1076096519342281702976974954331265625 := by decide
theorem one_twenty_four : 1000000 * 64426327186252586352516213145636228416 <
    64800 * 996156339922661854107667515899188684375 := by decide
theorem two_forty_seven : 1000000 * 711973764542879415688127193 <
    64800 * 10998622697054381229747156250 := by decide
#print axioms working_pairs
#print axioms eleven
end WildSieve.SocketTransfers
