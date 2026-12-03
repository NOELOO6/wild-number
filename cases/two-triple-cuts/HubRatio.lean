import Mathlib.Tactic.Linarith

namespace WildNumber.HubRatio

/-- A graph with no edges contributes no error. On every other graph, odd
truncation subtracts its nonnegative NBC remainder. The remainder for an
induced subgraph is bounded by that of its parent. -/
theorem signedTruncation (p q small large a : ℚ)
    (hbound : a ≤ 1) (hs : 0 ≤ small) (hl : small ≤ large) :
    (p-large) - a*(q-small) ≤ p-a*q := by
  have h := mul_nonneg (sub_nonneg.mpr hbound) hs
  nlinarith

/-- Component counts on a short-free six-frame. The difference between its
long-failure loss and that of the nine-frame can arise only if the single
marked block belongs to each of the outstanding components. -/
theorem weightedLoss (p6 p9 z6 z9 full hit a : ℚ)
    (ha : 0 ≤ a) (hbound : a ≤ 1) (loss : z6-p6 ≤ full)
    (removed : (z6-p6) - (z9-p9) ≤ hit) :
    z6-a*z9-((1-a)*full+a*hit) ≤ p6-a*p9 := by
  have first := mul_nonneg (sub_nonneg.mpr hbound) (sub_nonneg.mpr loss)
  have second := mul_nonneg ha (sub_nonneg.mpr removed)
  nlinarith

/-- The expected number of blocked triples on connected frames is the
number of triples times the mass lost by splitting off a fine block. -/
theorem fewerThanFortyTwo (p6 p9 badMean : ℚ)
    (incidence : badMean = 84*(p9-p6)) (ratio : p9/2 < p6) :
    badMean < 42*p9 := by linarith

theorem sufficientForWinner (p6 p9 badMean : ℚ)
    (incidence : badMean = 84*(p9-p6)) (ratio : 2*p9/3 < p6) :
    badMean < 28*p9 := by linarith

theorem sufficientWithoutStars (p6 p9 star badMean : ℚ)
    (incidence : badMean = 84*(p9-p6)) (ratio : 25*p9/42+star/14 < p6) :
    badMean < 34*p9-6*star := by linarith

end WildNumber.HubRatio
