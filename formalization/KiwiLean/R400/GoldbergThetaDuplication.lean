module

public import KiwiLean.R400.JacobiGoldberg
public import KiwiLean.R400.ThetaDuplication
public import KiwiLean.R400.ThetaDoublingDerivative

@[expose] public section

/-!
# Apply the parity duplication to R400's theta3 and theta2

The ordinary, half-offset and alternating Gaussian sums are identified
with the exact previously checked theta series. The twisted square
supplies the nonzero quartic difference, not a separate modular input.
-/

namespace KiwiLean.R400.GoldbergThetaDuplication

open JacobiProduct JacobiNormalization JacobiGoldberg StripAmplitude IntervalReplay SampleD
open ThetaDuplication ThetaDoublingDerivative
noncomputable section

def logQ (τ : ℂ) : ℂ := Complex.I * (Real.pi : ℂ) * τ

theorem logQ_negative {τ : ℂ} (h : τ ∈ upper) : (logQ τ).re < 0 := by
  change 0 < τ.im at h
  simpa [logQ, Complex.mul_re, Complex.mul_im] using neg_lt_zero.mpr (mul_pos Real.pi_pos h)

theorem gaussian_eq_bilateral (L a : ℂ) :
    gaussian L a = Complex.exp (a ^ 2 * L) * bilateralTheta L (Complex.exp (2 * a * L)) := by
  unfold gaussian bilateralTheta
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [gaussianTerm, bilateralTerm, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem thetaThree_gaussian {τ : ℂ} (h : τ ∈ upper) :
    thetaSeries 1 τ = gaussian (logQ τ) 0 := by
  rw [gaussian_eq_bilateral]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, Complex.exp_zero, one_mul]
  change thetaSeries 1 τ = bilateralTheta (JacobiGoldberg.logNome τ) 1
  rw [square_bilateral h]
  simp [thetaSeries, thetaPrefactor]

theorem thetaTwo_gaussian {τ : ℂ} (h : τ ∈ upper) :
    thetaSeries 2 τ = gaussian (logQ τ) (1 / 2) := by
  rw [gaussian_eq_bilateral]
  have hExp : Complex.exp (2 * (1 / 2 : ℂ) * logQ τ) = exactNome τ := by
    change Complex.exp (2 * (1 / 2 : ℂ) * logQ τ) = Complex.exp (logQ τ)
    congr 1
    ring
  rw [hExp]
  have bil :
      bilateralTheta (logQ τ) (exactNome τ) = 2 * powerSeries (thetaCoefficient 2) (exactNome τ) := by
    rw [powerSeries_pronic 2 (by decide)]
    exact pronic_bilateral h
  rw [bil]
  unfold thetaSeries thetaPrefactor quarterPrefactor
  simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]
  have phase : Complex.exp ((Complex.I * (Real.pi : ℂ) / 4) * τ) =
      Complex.exp ((1 / 2 : ℂ) ^ 2 * logQ τ) := by
    unfold logQ
    congr 1
    ring
  rw [phase]
  ring

private theorem sign_pow (n : ℤ) : (-1 : ℂ) ^ n = (n.negOnePow : ℂ) := by
  rw [Int.coe_negOnePow]
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc, ← inv_pow]

private theorem thetaThree_shift_twist (τ : ℂ) :
    gaussian (logQ (τ + 1)) 0 = gaussianTwist (logQ τ) := by
  unfold gaussian gaussianTwist
  apply tsum_congr
  intro n
  simp only [gaussianTerm, gaussianTwistTerm, add_zero]
  have expSign : Complex.exp ((n : ℂ) ^ 2 * ((Real.pi : ℂ) * Complex.I)) = (-1 : ℂ) ^ n := by
    have mulSquare : (n : ℂ) ^ 2 = ((n * n : ℤ) : ℂ) := by push_cast; ring
    rw [mulSquare, Complex.exp_int_mul, Complex.exp_pi_mul_I, sign_pow, Int.negOnePow_mul_self, ← sign_pow]
  have expArg : (n : ℂ) ^ 2 * logQ (τ + 1) =
      (n : ℂ) ^ 2 * logQ τ + (n : ℂ) ^ 2 * ((Real.pi : ℂ) * Complex.I) := by unfold logQ; ring
  rw [expArg, Complex.exp_add, expSign, mul_comm]

theorem thetaSeries_nonzero (t : ℕ) {τ : ℂ} (h : τ ∈ upper) : thetaSeries t τ ≠ 0 := by
  rw [jacobiSeriesIdentity t h]
  exact thetaProduct_ne_zero t h

theorem thetaSeries_differentiableAt (t : ℕ) {τ : ℂ} (h : τ ∈ upper) :
    DifferentiableAt ℂ (thetaSeries t) τ := by
  unfold thetaSeries
  exact (thetaPrefactor_differentiable t τ).fun_mul (thetaSeriesCore_hasDerivAt t h).differentiableAt

private theorem twiceIn {τ : ℂ} (h : τ ∈ upper) : 2 * τ ∈ upper := by
  change 0 < τ.im at h
  change 0 < (2 * τ).im
  simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) h

private theorem twoLog (τ : ℂ) : logQ (2 * τ) = 2 * logQ τ := by unfold logQ; ring

theorem thetaQuartic_difference {τ : ℂ} (h : τ ∈ upper) :
    thetaSeries 1 τ ^ 4 - thetaSeries 2 τ ^ 4 = thetaSeries 1 (τ + 1) ^ 4 := by
  have hplus : τ + 1 ∈ upper := by
    change 0 < τ.im at h
    change 0 < (τ + 1).im
    simpa using h
  rw [thetaThree_gaussian h, thetaTwo_gaussian h, thetaThree_gaussian hplus, thetaThree_shift_twist]
  let L := logQ τ
  change gaussian L 0 ^ 4 - gaussian L (1 / 2) ^ 4 = gaussianTwist L ^ 4
  have hz := logQ_negative h
  calc
    _ = (gaussian L 0 ^ 2) ^ 2 - (gaussian L (1 / 2) ^ 2) ^ 2 := by ring
    _ = (gaussianTwist L ^ 2) ^ 2 := by
      rw [gaussian_zero_duplication hz, gaussian_half_duplication hz, gaussian_twist_duplication hz]
      ring
    _ = _ := by ring

theorem actualDuplicationData : DuplicationData (thetaSeries 1) (thetaSeries 2) where
  diffA := fun _ h => thetaSeries_differentiableAt 1 h
  diffB := fun _ h => thetaSeries_differentiableAt 2 h
  nonzero := fun τ h => by
    refine ⟨thetaSeries_nonzero 1 h, thetaSeries_nonzero 2 h, ?_⟩
    have hplus : τ + 1 ∈ upper := by
      change 0 < τ.im at h
      change 0 < (τ + 1).im
      simpa using h
    rw [thetaQuartic_difference h]
    exact pow_ne_zero 4 (thetaSeries_nonzero 1 hplus)
  squareA := fun τ h => by
    have h2 := twiceIn h
    rw [thetaThree_gaussian h, thetaThree_gaussian h2, thetaTwo_gaussian h2, twoLog]
    exact gaussian_zero_duplication (logQ_negative h)
  squareB := fun τ h => by
    have h2 := twiceIn h
    rw [thetaTwo_gaussian h, thetaThree_gaussian h2, thetaTwo_gaussian h2, twoLog,
      gaussian_half_duplication (logQ_negative h)]
    ring

end
end KiwiLean.R400.GoldbergThetaDuplication
