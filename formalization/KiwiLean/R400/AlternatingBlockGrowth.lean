import KiwiLean.R400.NormalizedBlockGrowth
import Mathlib.Tactic.LinearCombination

/-!
# R400: the actual signed alternating-block step

For A^m B^n multiplying on the left, all four signed formulas reduce
to the normalized magnitude recurrence. The determinant ensures that
sign(b) sign(c) = sign(d) when the top-left entry is positive. The
absolute entries therefore share one correction sign. The potential
|top-left|−|bottom-right| avoids a separate signed trace comparison.
-/

namespace KiwiLean.R400

private theorem exists_signed_abs (x : ℤ) :
    ∃ e : ℤ, (e = -1 ∨ e = 1) ∧ x = e * |x| := by
  by_cases nonnegative : 0 ≤ x
  · exact ⟨1, .inr rfl, by rw [one_mul, abs_of_nonneg nonnegative]⟩
  · exact ⟨-1, .inl rfl, by rw [neg_one_mul, abs_of_neg (lt_of_not_ge nonnegative), neg_neg]⟩

private theorem signed_unit_mul {a b : ℤ} (aUnit : a = -1 ∨ a = 1)
    (bUnit : b = -1 ∨ b = 1) : a * b = -1 ∨ a * b = 1 := by
  rcases aUnit with rfl | rfl <;> rcases bUnit with rfl | rfl <;> norm_num

private theorem signed_unit_square {e : ℤ} (unit : e = -1 ∨ e = 1) : e * e = 1 := by
  rcases unit with rfl | rfl <;> norm_num

private theorem signed_unit_abs {e : ℤ} (unit : e = -1 ∨ e = 1) : |e| = 1 := by
  rcases unit with rfl | rfl <;> norm_num

private theorem abs_factor_of_unit {e x : ℤ} (unit : |e| = 1) (positive : 0 ≤ x) :
    |e * x| = x := by rw [abs_mul, unit, abs_of_nonneg positive, one_mul]

private theorem beAlternatingBlockGrowth_positive_top {a b c d m n : ℤ}
    (aPositive : 0 < a) (decreasing : BEDecreasing a b c d)
    (determinant : a * d - b * c = 1) (dNonzero : d ≠ 0)
    (mNonzero : m ≠ 0) (nNonzero : n ≠ 0) :
    let α := (1 - 4 * m * n) * a + 2 * m * c
    let β := (1 - 4 * m * n) * b + 2 * m * d
    let γ := -2 * n * a + c
    let δ := -2 * n * b + d
    BEDecreasing α β γ δ ∧
      beDecreasingSlack a b c d ≤ beDecreasingSlack α β γ δ ∧
      |a| - |d| + (|m| + |n|) * beDecreasingSlack a b c d ≤ |α| - |δ| := by
  let A := |a|
  let B := |b|
  let C := |c|
  let D := |d|
  let μ := |m|
  let ν := |n|
  have aRep : a = A := (abs_of_pos aPositive).symm
  obtain ⟨sB, bUnit, bRep⟩ := exists_signed_abs b
  obtain ⟨sC, cUnit, cRep⟩ := exists_signed_abs c
  obtain ⟨sD, dUnit, dRep⟩ := exists_signed_abs d
  obtain ⟨sM, mUnit, mRep⟩ := exists_signed_abs m
  obtain ⟨sN, nUnit, nRep⟩ := exists_signed_abs n
  change b = sB * B at bRep
  change c = sC * C at cRep
  change d = sD * D at dRep
  change m = sM * μ at mRep
  change n = sN * ν at nRep
  have dBelowB : D < B := decreasing.bottomBelowRight
  have dBelowC : D < C := decreasing.bottomBelowLeft
  have bBelowA : B < A := decreasing.rightBelowTop
  have cBelowA : C < A := decreasing.leftBelowTop
  have dPositive : 0 < D := abs_pos.mpr dNonzero
  have bPositive : 0 < B := dPositive.trans dBelowB
  have cPositive : 0 < C := dPositive.trans dBelowC
  have aPositive' : 0 < A := bPositive.trans bBelowA
  have μPositive : 1 ≤ μ := by
    have : 0 < μ := abs_pos.mpr mNonzero
    omega
  have νPositive : 1 ≤ ν := by
    have : 0 < ν := abs_pos.mpr nNonzero
    omega
  have signDeterminant : sD * (A * D) - (sB * sC) * (B * C) = 1 := by
    calc
      _ = A * (sD * D) - (sB * B) * (sC * C) := by ring
      _ = _ := by rw [← aRep, ← dRep, ← bRep, ← cRep, determinant]
  have signAgreement : sD = sB * sC := by
    have aDPositive : 0 < A * D := mul_pos aPositive' dPositive
    have bCPositive : 0 < B * C := mul_pos bPositive cPositive
    rcases dUnit with dMinus | dPlus <;>
      rcases signed_unit_mul bUnit cUnit with bcMinus | bcPlus
    · exact dMinus.trans bcMinus.symm
    · rw [dMinus, bcPlus] at signDeterminant
      nlinarith
    · rw [dPlus, bcMinus] at signDeterminant
      omega
    · exact dPlus.trans bcPlus.symm
  let σ := sM * sN
  let ε := -(sN * sC)
  let K := 4 * μ * ν - σ
  have σUnit : σ = -1 ∨ σ = 1 := signed_unit_mul mUnit nUnit
  have εUnit : ε = -1 ∨ ε = 1 := by
    rcases signed_unit_mul nUnit cUnit with smaller | larger
    · exact .inr (by simp [ε, smaller])
    · exact .inl (by simp [ε, larger])
  have leading : 4 * μ * ν - 1 ≤ K := by
    rcases σUnit with minus | plus <;> unfold K <;> omega
  have σSq := signed_unit_square σUnit
  have snSq := signed_unit_square nUnit
  have multiplySigns : m * n = σ * (μ * ν) := by rw [mRep, nRep]; unfold σ; ring
  have leadingSigned : 1 - 4 * m * n = -σ * K := by
    have four : 4 * m * n = 4 * (m * n) := by ring
    rw [four, multiplySigns]
    unfold K
    linear_combination -σSq
  have correctionTop : -σ * ε = sM * sC := by
    dsimp [σ, ε]
    linear_combination sM * sC * snSq
  have correctionBottom : -sN * ε = sC := by
    unfold ε
    linear_combination sC * snSq
  let α := (1 - 4 * m * n) * a + 2 * m * c
  let β := (1 - 4 * m * n) * b + 2 * m * d
  let γ := -2 * n * a + c
  let δ := -2 * n * b + d
  let A' := K * A + 2 * ε * μ * C
  let B' := K * B + 2 * ε * μ * D
  let C' := 2 * ν * A + ε * C
  let D' := 2 * ν * B + ε * D
  have αSign : α = -σ * A' := by
    unfold α A'
    rw [leadingSigned, aRep, mRep, cRep]
    linear_combination -(2 * μ * C) * correctionTop
  have βSign : β = (-σ * sB) * B' := by
    unfold β B'
    rw [leadingSigned, bRep, mRep, dRep, signAgreement]
    linear_combination -(2 * μ * sB * D) * correctionTop
  have γSign : γ = -sN * C' := by
    unfold γ C'
    rw [nRep, aRep, cRep]
    linear_combination -C * correctionBottom
  have δSign : δ = (-sN * sB) * D' := by
    unfold δ D'
    rw [nRep, bRep, dRep, signAgreement]
    linear_combination -(sB * D) * correctionBottom
  have slack : 0 ≤ A - B - C + D :=
    (beDecreasingSlack_nonneg_and_zero_trace decreasing determinant dNonzero).1
  obtain ⟨δPos, δβ, βα, δγ, γα, growsSlack, growsPotential⟩ := beNormalizedBlockGrowth
    dPositive.le dBelowB bBelowA dBelowC cBelowA slack μPositive νPositive leading εUnit
  have absAlpha : |α| = A' := by
    rw [αSign]
    exact abs_factor_of_unit (by rw [abs_neg, signed_unit_abs σUnit]) (by
      change 0 ≤ K * A + 2 * ε * μ * C
      linarith)
  have absBeta : |β| = B' := by
    rw [βSign]
    exact abs_factor_of_unit (by rw [abs_mul, abs_neg, signed_unit_abs σUnit,
      signed_unit_abs bUnit, one_mul]) (by
        change 0 ≤ K * B + 2 * ε * μ * D
        linarith)
  have absGamma : |γ| = C' := by
    rw [γSign]
    exact abs_factor_of_unit (by rw [abs_neg, signed_unit_abs nUnit]) (by
      change 0 ≤ 2 * ν * A + ε * C
      linarith)
  have absDelta : |δ| = D' := by
    rw [δSign]
    exact abs_factor_of_unit (by rw [abs_mul, abs_neg, signed_unit_abs nUnit,
      signed_unit_abs bUnit, one_mul]) δPos.le
  change BEDecreasing α β γ δ ∧
    beDecreasingSlack a b c d ≤ beDecreasingSlack α β γ δ ∧
    |a| - |d| + (|m| + |n|) * beDecreasingSlack a b c d ≤ |α| - |δ|
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [absDelta, absBeta] using δβ
  · simpa only [absBeta, absAlpha] using βα
  · simpa only [absDelta, absGamma] using δγ
  · simpa only [absGamma, absAlpha] using γα
  · simpa only [beDecreasingSlack, absAlpha, absBeta, absGamma, absDelta] using growsSlack
  · simpa only [beDecreasingSlack, absAlpha, absDelta] using growsPotential

/-- Prepending the actual alternating block A^m B^n preserves the
decreasing shape and the slack. The increase of |a|−|d| pays at least
the old slack multiplied by the length of the prepended block. -/
theorem beAlternatingBlockGrowth {a b c d m n : ℤ}
    (decreasing : BEDecreasing a b c d)
    (determinant : a * d - b * c = 1) (dNonzero : d ≠ 0)
    (mNonzero : m ≠ 0) (nNonzero : n ≠ 0) :
    let α := (1 - 4 * m * n) * a + 2 * m * c
    let β := (1 - 4 * m * n) * b + 2 * m * d
    let γ := -2 * n * a + c
    let δ := -2 * n * b + d
    BEDecreasing α β γ δ ∧
      beDecreasingSlack a b c d ≤ beDecreasingSlack α β γ δ ∧
      |a| - |d| + (|m| + |n|) * beDecreasingSlack a b c d ≤ |α| - |δ| := by
  by_cases positiveTop : 0 < a
  · exact beAlternatingBlockGrowth_positive_top positiveTop decreasing determinant dNonzero
      mNonzero nNonzero
  · have aNonzero : a ≠ 0 := by
      intro zero
      have below := decreasing.rightBelowTop
      rw [zero, abs_zero] at below
      exact (not_lt_of_ge (abs_nonneg _)) below
    have negativeTop : 0 < -a := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt positiveTop) aNonzero)
    have reflected : BEDecreasing (-a) (-b) (-c) (-d) := by
      constructor <;> simp only [abs_neg]
      · exact decreasing.bottomBelowRight
      · exact decreasing.rightBelowTop
      · exact decreasing.bottomBelowLeft
      · exact decreasing.leftBelowTop
    have reflectedDet : (-a) * (-d) - (-b) * (-c) = 1 := by simpa using determinant
    have growth := beAlternatingBlockGrowth_positive_top negativeTop reflected reflectedDet
      (neg_ne_zero.mpr dNonzero) mNonzero nNonzero
    dsimp only at growth ⊢
    simp only [mul_neg, ← neg_add, beDecreasingSlack, abs_neg] at growth
    have shape := growth.1
    have originalShape : BEDecreasing ((1 - 4 * m * n) * a + 2 * m * c)
        ((1 - 4 * m * n) * b + 2 * m * d) (-2 * n * a + c) (-2 * n * b + d) := by
      constructor
      · simpa only [abs_neg] using shape.bottomBelowRight
      · simpa only [abs_neg] using shape.rightBelowTop
      · simpa only [abs_neg] using shape.bottomBelowLeft
      · simpa only [abs_neg] using shape.leftBelowTop
    exact ⟨originalShape, growth.2⟩

end KiwiLean.R400
