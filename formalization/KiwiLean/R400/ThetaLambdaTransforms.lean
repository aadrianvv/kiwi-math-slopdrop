module

public import KiwiLean.R400.ThetaLambdaLaw

@[expose] public section

/-!
# R400 §2: exact S and T actions on the theta-ratio lambda

The two-variable Fourier theta transformation supplies S. The positive
half-offset squares supply the quarter-phase under T. Together with
the verified quartic identity these give the exact two target Möbius
transformations, without a modular covering or a path-lift premise.
-/

namespace KiwiLean.R400.ThetaLambdaTransforms

open JacobiProduct JacobiNormalization JacobiIdentification JacobiGoldberg
open ThetaDuplication GoldbergThetaDuplication ThetaLambdaLaw StripAmplitude IntervalReplay
noncomputable section

def S (τ : ℂ) : ℂ := -1 / τ
def T (τ : ℂ) : ℂ := τ + 1

theorem tau_ne_zero {τ : ℂ} (h : τ ∈ upper) : τ ≠ 0 := by
  intro z
  change 0 < τ.im at h
  rw [z, Complex.zero_im] at h
  exact lt_irrefl _ h

theorem S_upper {τ : ℂ} (h : τ ∈ upper) : S τ ∈ upper := by
  have hi : 0 < τ.im := h
  have ht := tau_ne_zero h
  change 0 < (S τ).im
  rw [S, Complex.div_im]
  simp only [Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, neg_zero,
    zero_mul, neg_one_mul]
  rw [zero_div, zero_sub, neg_div, neg_neg]
  exact div_pos hi (Complex.normSq_pos.mpr ht)

theorem T_upper {τ : ℂ} (h : τ ∈ upper) : T τ ∈ upper := by
  change 0 < τ.im at h
  change 0 < (τ + 1).im
  simpa using h

private theorem pi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

private theorem logNome_div_piI (τ : ℂ) : logNome τ / ((Real.pi : ℂ) * Complex.I) = τ := by
  unfold logNome
  field_simp [pi_ne, Complex.I_ne_zero]

private theorem logNome_div_twoPiI (τ : ℂ) :
    logNome τ / (2 * (Real.pi : ℂ) * Complex.I) = τ / 2 := by
  unfold logNome
  field_simp [pi_ne, Complex.I_ne_zero]

private theorem exp_even_int (j : ℤ) (h : Even j) :
    Complex.exp ((j : ℂ) * ((Real.pi : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I, h.neg_one_zpow]

theorem thetaThree_as_Theta {τ : ℂ} (h : τ ∈ upper) :
    thetaSeries 1 τ = jacobiTheta₂ 0 τ := by
  have bridge : thetaSeries 1 τ = bilateralTheta (logNome τ) 1 := by
    rw [square_bilateral h]
    simp [thetaSeries, thetaPrefactor]
  have exactTheta := bilateralTheta_eq_mathlib (logNome τ) 0
  rw [Complex.exp_zero, zero_div, logNome_div_piI] at exactTheta
  exact bridge.trans exactTheta

theorem thetaTwo_as_Theta {τ : ℂ} (h : τ ∈ upper) :
    thetaSeries 2 τ = Complex.exp (logNome τ / 4) * jacobiTheta₂ (τ / 2) τ := by
  have exactTheta := bilateralTheta_eq_mathlib (logNome τ) (logNome τ)
  change bilateralTheta (logNome τ) (exactNome τ) = _ at exactTheta
  rw [logNome_div_piI, logNome_div_twoPiI] at exactTheta
  have pref : quarterPrefactor τ = 2 * Complex.exp (logNome τ / 4) := by
    unfold quarterPrefactor logNome
    congr 2
    ring
  unfold thetaSeries thetaPrefactor
  simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]
  rw [pref, powerSeries_pronic 2 (by decide), ← exactTheta, pronic_bilateral h]
  ring

theorem thetaThree_T_as_Theta {τ : ℂ} (h : τ ∈ upper) :
    thetaSeries 1 (T τ) = jacobiTheta₂ (1 / 2) τ := by
  rw [thetaThree_as_Theta (T_upper h)]
  unfold jacobiTheta₂
  apply tsum_congr
  intro j
  have shift : Complex.exp (((j : ℂ) ^ 2) * ((Real.pi : ℂ) * Complex.I)) =
      Complex.exp ((j : ℂ) * ((Real.pi : ℂ) * Complex.I)) := by
    have expArg : ((j : ℂ) ^ 2) * ((Real.pi : ℂ) * Complex.I) =
        ((j * (j - 1) : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) +
          (j : ℂ) * ((Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [expArg, Complex.exp_add, exp_even_int _ (Int.even_mul_pred_self j), one_mul]
  unfold jacobiTheta₂_term T
  have l : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * 0 +
      (Real.pi : ℂ) * Complex.I * (j : ℂ) ^ 2 * (τ + 1) =
        (Real.pi : ℂ) * Complex.I * (j : ℂ) ^ 2 * τ +
          (j : ℂ) ^ 2 * ((Real.pi : ℂ) * Complex.I) := by ring
  have r : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (1 / 2) +
      (Real.pi : ℂ) * Complex.I * (j : ℂ) ^ 2 * τ =
        (Real.pi : ℂ) * Complex.I * (j : ℂ) ^ 2 * τ +
          (j : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
  rw [l, r, Complex.exp_add, Complex.exp_add, shift]

/-- The quarter-phase comes from the half-integer squares, not from a
choice of square root of a transformed theta constant. -/
theorem thetaTwo_T {τ : ℂ} (h : τ ∈ upper) :
    thetaSeries 2 (T τ) =
      Complex.exp (((Real.pi : ℂ) * Complex.I) / 4) * thetaSeries 2 τ := by
  rw [thetaTwo_gaussian (T_upper h), thetaTwo_gaussian h]
  unfold gaussian
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  unfold gaussianTerm logQ T
  have expArg : ((j : ℂ) + 1 / 2) ^ 2 * (Complex.I * (Real.pi : ℂ) * (τ + 1)) =
      ((j * (j + 1) : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) +
        (((Real.pi : ℂ) * Complex.I) / 4 + ((j : ℂ) + 1 / 2) ^ 2 * (Complex.I * (Real.pi : ℂ) * τ)) :=
    by push_cast; ring
  rw [expArg, Complex.exp_add, exp_even_int _ (Int.even_mul_succ_self j), one_mul, Complex.exp_add]

def SFactor (τ : ℂ) : ℂ := (-Complex.I * τ) ^ (1 / 2 : ℂ)

theorem SFactor_ne_zero {τ : ℂ} (h : τ ∈ upper) : SFactor τ ≠ 0 := by
  unfold SFactor
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl <| mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (tau_ne_zero h)

/-- Ordinary theta under S, using Mathlib's two-variable transformation
at the zero auxiliary coordinate. -/
theorem thetaThree_S {τ : ℂ} (h : τ ∈ upper) :
    thetaSeries 1 (S τ) = SFactor τ * thetaSeries 1 τ := by
  rw [thetaThree_as_Theta (S_upper h), thetaThree_as_Theta h]
  have transform := jacobiTheta₂_functional_equation 0 τ
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, Complex.exp_zero,
    mul_one] at transform
  change jacobiTheta₂ 0 τ = 1 / SFactor τ * jacobiTheta₂ 0 (S τ) at transform
  rw [transform, ← mul_assoc, mul_one_div_cancel (SFactor_ne_zero h), one_mul]

/-- Half-offset theta exchanges with the alternating theta under S.
The exp(πτ'/4) from theta2 cancels exactly the quadratic Poisson phase
at the auxiliary argument 1/2. -/
theorem thetaTwo_S {τ : ℂ} (h : τ ∈ upper) :
    thetaSeries 2 (S τ) = SFactor τ * thetaSeries 1 (T τ) := by
  rw [thetaTwo_as_Theta (S_upper h), thetaThree_T_as_Theta h]
  have transform := jacobiTheta₂_functional_equation (1 / 2) τ
  have harg : (1 / 2 : ℂ) / τ = -(S τ / 2) := by unfold S; ring
  have phase : -(Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) ^ 2 / τ = logNome (S τ) / 4 := by
    unfold logNome S
    ring
  rw [harg, phase, jacobiTheta₂_neg_left] at transform
  change jacobiTheta₂ (1 / 2) τ =
    1 / SFactor τ * Complex.exp (logNome (S τ) / 4) * jacobiTheta₂ (S τ / 2) (S τ) at transform
  rw [transform, ← mul_assoc, ← mul_assoc, mul_one_div_cancel (SFactor_ne_zero h), one_mul]

/-- The two source identities, with the manuscript's orientation. -/
theorem thetaLambda_S {τ : ℂ} (h : τ ∈ upper) :
    thetaLambda (S τ) = 1 - thetaLambda τ := by
  have c4 := pow_ne_zero 4 (SFactor_ne_zero h)
  have a4 := pow_ne_zero 4 (thetaSeries_nonzero 1 h)
  rw [thetaLambda, thetaTwo_S h, thetaThree_S h, mul_pow, mul_pow, mul_div_mul_left _ _ c4]
  change thetaSeries 1 (τ + 1) ^ 4 / thetaSeries 1 τ ^ 4 = 1 - thetaLambda τ
  rw [← thetaQuartic_difference h, sub_div, div_self a4, thetaLambda]

theorem thetaLambda_T {τ : ℂ} (h : τ ∈ upper) :
    thetaLambda (T τ) = thetaLambda τ / (thetaLambda τ - 1) := by
  have phase :
      Complex.exp (((Real.pi : ℂ) * Complex.I) / 4) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((4 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I / 4) = (Real.pi : ℂ) * Complex.I := by
      norm_num
      ring
    rw [harg, Complex.exp_pi_mul_I]
  have a4 := pow_ne_zero 4 (thetaSeries_nonzero 1 h)
  unfold thetaLambda
  rw [thetaTwo_T h, mul_pow, phase, neg_one_mul, T, ← thetaQuartic_difference h]
  have denom :
      thetaSeries 2 τ ^ 4 / thetaSeries 1 τ ^ 4 - 1 =
        -(thetaSeries 1 τ ^ 4 - thetaSeries 2 τ ^ 4) / thetaSeries 1 τ ^ 4 := by
    rw [neg_div, sub_div, div_self a4, neg_sub]
  rw [denom, div_div_div_cancel_right₀ a4, div_neg, neg_div]

theorem thetaLambda_U {τ : ℂ} (h : τ ∈ upper) :
    thetaLambda (T (S τ)) = (thetaLambda τ - 1) / thetaLambda τ := by
  rw [thetaLambda_T (S_upper h), thetaLambda_S h]
  have aNZ := (thetaLambdaData.avoids τ h).1
  have denom : 1 - thetaLambda τ - 1 = -thetaLambda τ := by ring
  rw [denom]
  field_simp [aNZ]
  ring

theorem thetaLambda_T_squared {τ : ℂ} (h : τ ∈ upper) :
    thetaLambda (T (T τ)) = thetaLambda τ := by
  rw [thetaLambda_T (T_upper h), thetaLambda_T h]
  have hdiff : thetaLambda τ - 1 ≠ 0 := sub_ne_zero.mpr (thetaLambdaData.avoids τ h).2
  have denom : thetaLambda τ / (thetaLambda τ - 1) - 1 =
      1 / (thetaLambda τ - 1) := by
    calc
      _ = thetaLambda τ / (thetaLambda τ - 1) - (thetaLambda τ - 1) / (thetaLambda τ - 1) := by
        rw [div_self hdiff]
      _ = _ := by rw [← sub_div]; congr 1; ring
  rw [denom]
  field_simp

end
end KiwiLean.R400.ThetaLambdaTransforms
