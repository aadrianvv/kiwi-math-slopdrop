import KiwiLean.R400.DecreasingMatrices

/-!
# R400: one alternating block grows the diagonal-separation potential

Instead of tracking the signed trace in each case of Bergweiler–Eremenko
Lemma 3.2, track |top-left|−|bottom-right|, a lower bound for the
trace magnitude. The absolute entry updates have a single form with a
sign epsilon and a leading coefficient K. Both choices of the sign
preserve the decreasing shape and the slack. The same computation
pays at least (|m|+|n|) times the incoming slack.
-/

namespace KiwiLean.R400

/-- The normalized magnitude computation underlying the actual signed
matrix block step. All four letters in this lemma denote integer
absolute entries, so the sign only appears in the two correction terms. -/
theorem beNormalizedBlockGrowth {A B C D μ ν K ε : ℤ}
    (dNonnegative : 0 ≤ D) (dBelowB : D < B) (bBelowA : B < A)
    (dBelowC : D < C) (cBelowA : C < A) (slack : 0 ≤ A - B - C + D)
    (μPositive : 1 ≤ μ) (νPositive : 1 ≤ ν) (leading : 4 * μ * ν - 1 ≤ K)
    (epsilon : ε = -1 ∨ ε = 1) :
    let α := K * A + 2 * ε * μ * C
    let β := K * B + 2 * ε * μ * D
    let γ := 2 * ν * A + ε * C
    let δ := 2 * ν * B + ε * D
    0 < δ ∧ δ < β ∧ β < α ∧ δ < γ ∧ γ < α ∧
      A - B - C + D ≤ α - β - γ + δ ∧
      A - D + (μ + ν) * (A - B - C + D) ≤ α - δ := by
  let α := K * A + 2 * ε * μ * C
  let β := K * B + 2 * ε * μ * D
  let γ := 2 * ν * A + ε * C
  let δ := 2 * ν * B + ε * D
  have aNonnegative : 0 ≤ A := by omega
  have bNonnegative : 0 ≤ B := by omega
  have cNonnegative : 0 ≤ C := by omega
  have μNonnegative : 0 ≤ μ := by omega
  have νNonnegative : 0 ≤ ν := by omega
  have aGap : C - D ≤ A - B := by omega
  have μνGeμ : μ ≤ μ * ν := by
    nlinarith [mul_nonneg μNonnegative (sub_nonneg.mpr νPositive)]
  have cross : 0 ≤ (μ - 1) * (ν - 1) :=
    mul_nonneg (sub_nonneg.mpr μPositive) (sub_nonneg.mpr νPositive)
  have leadingLarge : 2 * μ ≤ K - 1 := by linarith
  have leadingAfterν : 2 * μ - 1 ≤ K - 2 * ν := by nlinarith
  have kNonnegative : 0 ≤ K := by omega
  have aMinusBPaid : K * (C - D) ≤ K * (A - B) :=
    mul_le_mul_of_nonneg_left aGap kNonnegative
  have cMinusDPaid : (2 * ν) * (C - D) ≤ (2 * ν) * (A - B) :=
    mul_le_mul_of_nonneg_left aGap (by omega)
  have δPositive : 0 < δ := by
    have twiceB : B ≤ (2 * ν) * B := by
      nlinarith [mul_nonneg bNonnegative (show 0 ≤ 2 * ν - 1 by omega)]
    rcases epsilon with rfl | rfl <;> dsimp [δ] <;> nlinarith
  have βBelowα : β < α := by
    have strictPay : 0 < (K - 2 * μ) * (C - D) :=
      mul_pos (by omega) (by omega)
    rcases epsilon with rfl | rfl <;> dsimp [α, β] <;> nlinarith
  have δBelowγ : δ < γ := by
    have strictPay : 0 < (2 * ν - 1) * (C - D) :=
      mul_pos (by omega) (by omega)
    rcases epsilon with rfl | rfl <;> dsimp [γ, δ] <;> nlinarith
  have γBelowα : γ < α := by
    have mainPay := mul_le_mul_of_nonneg_right leadingAfterν aNonnegative
    have strictPay : 0 < (2 * μ - 1) * (A - C) := mul_pos (by omega) (by omega)
    rcases epsilon with rfl | rfl <;> dsimp [α, γ] <;> nlinarith
  have δBelowβ : δ < β := by
    have mainPay := mul_le_mul_of_nonneg_right leadingAfterν bNonnegative
    have strictPay : 0 < (2 * μ - 1) * (B - D) := mul_pos (by omega) (by omega)
    rcases epsilon with rfl | rfl <;> dsimp [β, δ] <;> nlinarith
  have εFactorNonnegative : 0 ≤ K - 2 * ν + ε * (2 * μ - 1) := by
    rcases epsilon with rfl | rfl <;> omega
  have slackAmplified : A - B - C + D ≤ α - β - γ + δ := by
    have keepSlack := mul_nonneg (show 0 ≤ K - 2 * ν - 1 by omega) slack
    have extra := mul_nonneg εFactorNonnegative (sub_nonneg.mpr dBelowC.le)
    calc
      _ ≤ (K - 2 * ν) * (A - B - C + D) +
          (K - 2 * ν + ε * (2 * μ - 1)) * (C - D) := by nlinarith
      _ = _ := by dsimp [α, β, γ, δ]; ring
  have rawGrowth : (4 * μ * ν - 1) * A - 2 * ν * B - (2 * μ * C - D) ≤ α - δ := by
    have mainPay := mul_le_mul_of_nonneg_right leading aNonnegative
    have payCorrection : 0 ≤ 2 * μ * C - D := by
      nlinarith [mul_nonneg cNonnegative (show 0 ≤ 2 * μ - 1 by omega)]
    rcases epsilon with rfl | rfl <;> dsimp [α, δ] <;> nlinarith
  have cGain := mul_le_mul_of_nonneg_left (show A - B - C + D ≤ 2 * A - C by omega)
    (show 0 ≤ 2 * (μ - 1) by omega)
  have bGain := mul_le_mul_of_nonneg_left (show A - B - C + D ≤ 2 * A - B by omega)
    (show 0 ≤ 2 * (ν - 1) by omega)
  have extraCross := mul_nonneg cross aNonnegative
  have extraSlack := mul_nonneg (show 0 ≤ μ + ν - 2 by omega) slack
  have potential :
      A - D + (μ + ν) * (A - B - C + D) ≤ α - δ := by
    nlinarith [rawGrowth, cGain, bGain, extraCross, extraSlack]
  exact ⟨δPositive, δBelowβ, βBelowα, δBelowγ, γBelowα, slackAmplified, potential⟩

end KiwiLean.R400
