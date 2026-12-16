import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The central power-kernel normalization

This proves the whole-line normalization in the R189 proof, §2.4, lines 250–258.
The positive Gamma mixture reduces it to the Gaussian integral and the Gamma
recurrence. No lattice or asymptotic assumption enters.
-/

set_option maxHeartbeats 150000

noncomputable section

open MeasureTheory Set

namespace KiwiLean.R189.CentralPowerKernel

/-- The underlying whole-line kernel in the central interval. -/
def powerKernel (p u : ℝ) : ℝ := (1 + u ^ 2) ^ (-p)

/-- Exact whole-line integral from a positive Gamma mixture. We establish
product integrability by first integrating the Gaussian fibre, not by
assuming in advance that the power kernel is integrable. -/
theorem powerKernel_integral {p : ℝ} (pHalf : (1 / 2 : ℝ) < p) :
    Integrable (powerKernel p) ∧
      (∫ u : ℝ, powerKernel p u) = Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) / Real.Gamma p := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let g : ℝ → ℝ → ℝ := fun t u => t ^ (p - 1) * Real.exp (-((1 + u ^ 2) * t))
  let w : ℝ → ℝ := fun t => t ^ (p - 1 / 2 - 1) * Real.exp (-t)
  have pPos : 0 < p := by linarith
  have gammaPos := Real.Gamma_pos_of_pos pPos
  have wIntegrable : Integrable w μ := by
    change IntegrableOn w (Ioi (0 : ℝ))
    simpa only [w, mul_comm] using Real.GammaIntegral_convergent (sub_pos.mpr pHalf)
  have gFactor (t u : ℝ) :
      g t u = (t ^ (p - 1) * Real.exp (-t)) * Real.exp (-t * u ^ 2) := by
    dsimp only [g]
    rw [show -((1 + u ^ 2) * t) = -t + -t * u ^ 2 by ring, Real.exp_add, mul_assoc]
  have uIntegral {t : ℝ} (tPos : 0 < t) :
      (∫ u : ℝ, g t u) = Real.sqrt Real.pi * w t := by
    simp_rw [gFactor]
    rw [integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_eq_rpow t]
    dsimp only [w]
    rw [show p - 1 / 2 - 1 = p - 1 - 1 / 2 by ring, Real.rpow_sub tPos (p - 1) (1 / 2)]
    ring
  have uIntegrable {t : ℝ} (tPos : 0 < t) : Integrable (g t) := by
    change Integrable (fun u : ℝ => g t u)
    simp_rw [gFactor]
    exact (integrable_exp_neg_mul_sq tPos).const_mul (t ^ (p - 1) * Real.exp (-t))
  have gMeasurable : Measurable (Function.uncurry g) := by
    change Measurable
      (fun x : ℝ × ℝ => x.1 ^ (p - 1) * Real.exp (-((1 + x.2 ^ 2) * x.1)))
    exact (measurable_fst.pow_const _).mul
      (Real.measurable_exp.comp (((measurable_const.add (measurable_snd.pow_const (2 : ℕ))).mul
        measurable_fst).neg))
  have tPosAE : ∀ᵐ t : ℝ ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have gIntegrable : Integrable (Function.uncurry g) (μ.prod volume) := by
    apply (integrable_prod_iff gMeasurable.aestronglyMeasurable).mpr
    refine ⟨tPosAE.mono fun t tPos => uIntegrable tPos, ?_⟩
    refine (wIntegrable.const_mul (Real.sqrt Real.pi)).congr ?_
    filter_upwards [tPosAE] with t tPos
    change Real.sqrt Real.pi * w t = ∫ u : ℝ, ‖g t u‖
    rw [← uIntegral tPos]
    apply integral_congr_ae
    exact ae_of_all _ fun u => (Real.norm_of_nonneg (by unfold g; positivity)).symm
  have tIntegral (u : ℝ) :
      (∫ t : ℝ, g t u ∂μ) = powerKernel p u * Real.Gamma p := by
    dsimp only [g, μ, powerKernel]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi pPos (by positivity),
      one_div, Real.rpow_neg_eq_inv_rpow]
  have kernelTimesGammaIntegrable : Integrable (fun u => powerKernel p u * Real.Gamma p) := by
    have integrableFibre : Integrable (fun u : ℝ => ∫ t : ℝ, g t u ∂μ) :=
      gIntegrable.integral_prod_right
    simpa only [tIntegral] using integrableFibre
  have kernelIntegrable : Integrable (powerKernel p) := by
    convert kernelTimesGammaIntegrable.const_mul (Real.Gamma p)⁻¹ using 1
    ext u
    change powerKernel p u = (Real.Gamma p)⁻¹ * (powerKernel p u * Real.Gamma p)
    field_simp [gammaPos.ne']
  refine ⟨kernelIntegrable, (eq_div_iff gammaPos.ne').mpr ?_⟩
  rw [← integral_mul_const]
  calc
    _ = ∫ u : ℝ, ∫ t : ℝ, g t u ∂μ := by simp_rw [tIntegral]
    _ = ∫ t : ℝ, (∫ u : ℝ, g t u) ∂μ := (integral_integral_swap gIntegrable).symm
    _ = ∫ t : ℝ, Real.sqrt Real.pi * w t ∂μ :=
        integral_congr_ae (tPosAE.mono fun t ht => uIntegral ht)
    _ = Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) := by
        rw [integral_const_mul, Real.Gamma_eq_integral (sub_pos.mpr pHalf)]
        congr 1
        simp only [w, μ, mul_comm]

/-- The midpoint of Gamma at (p-1) and (p), followed by its functional equation. -/
theorem gamma_half_ratio_le {p : ℝ} (pOne : 1 < p) :
    Real.Gamma (p - 1 / 2) / Real.Gamma p ≤ Real.sqrt (1 / (p - 1)) := by
  have pPos : 0 < p := by linarith
  have prevPos : 0 < p - 1 := by linarith
  have gammaP := Real.Gamma_pos_of_pos pPos
  have gammaPrev := Real.Gamma_pos_of_pos prevPos
  have midpoint := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := p - 1) (t := p) (a := 1 / 2) (b := 1 / 2)
    prevPos pPos (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * (p - 1) + 1 / 2 * p = p - 1 / 2 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at midpoint
  have recurrence : Real.Gamma p = (p - 1) * Real.Gamma (p - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one prevPos.ne'
  calc
    _ ≤ (Real.sqrt (Real.Gamma (p - 1)) * Real.sqrt (Real.Gamma p)) / Real.Gamma p :=
      div_le_div_of_nonneg_right midpoint gammaP.le
    _ = Real.sqrt (Real.Gamma (p - 1) / Real.Gamma p) := by
      rw [Real.sqrt_div gammaPrev.le]
      have sqrtPos := Real.sqrt_pos.2 gammaP
      field_simp [gammaP.ne', sqrtPos.ne']
      exact Real.sq_sqrt gammaP.le
    _ = _ := by
      rw [recurrence]
      congr 1
      field_simp [prevPos.ne', gammaPrev.ne']

/-- The exact normalization on the whole real line in (12). -/
theorem central_normalization_eq {H : ℝ} (hOne : 1 < H) :
    Real.sqrt (H / (2 * Real.pi)) * (∫ u : ℝ, (1 + u ^ 2) ^ (-H / 2)) =
      Real.sqrt (H / 2) * Real.Gamma ((H - 1) / 2) / Real.Gamma (H / 2) := by
  have hPos : 0 < H := by linarith
  have pHalf : (1 / 2 : ℝ) < H / 2 := by linarith
  have scale : Real.sqrt (H / (2 * Real.pi)) * Real.sqrt Real.pi = Real.sqrt (H / 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero]
  rw [show -H / 2 = -(H / 2) by ring]
  change Real.sqrt (H / (2 * Real.pi)) * (∫ u : ℝ, powerKernel (H / 2) u) = _
  rw [(powerKernel_integral pHalf).2, ← mul_div_assoc, ← mul_assoc, scale,
    show H / 2 - 1 / 2 = (H - 1) / 2 by ring]

/-- The sharp-enough (H-2) denominator in the R189 normalization; no Beta
moments are needed for this part. -/
theorem central_normalization_le {H : ℝ} (hTwo : 2 < H) :
    Real.sqrt (H / (2 * Real.pi)) * (∫ u : ℝ, (1 + u ^ 2) ^ (-H / 2)) ≤
      Real.sqrt (H / (H - 2)) := by
  have hPos : 0 < H := by linarith
  have pOne : 1 < H / 2 := by linarith
  rw [central_normalization_eq (by linarith : 1 < H),
    mul_div_assoc, show (H - 1) / 2 = H / 2 - 1 / 2 by ring]
  calc
    _ ≤ Real.sqrt (H / 2) * Real.sqrt (1 / (H / 2 - 1)) :=
      mul_le_mul_of_nonneg_left (gamma_half_ratio_le pOne) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have denom : H / 2 - 1 ≠ 0 := by linarith
      have denom' : H - 2 ≠ 0 := by linarith
      field_simp [denom, denom']

/-- The literal scale (a=e^{200/H}) remains close to one at source ranks. -/
theorem lowScale_control {H : ℝ} (hLarge : 8192 ≤ H) :
    1 + 200 / H ≤ Real.exp (200 / H) ∧ Real.exp (200 / H) ≤ 21 / 20 := by
  have hPos : 0 < H := by linarith
  refine ⟨by simpa only [add_comm] using Real.add_one_le_exp (200 / H), ?_⟩
  have logLower := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 21 / 20 by norm_num)
  norm_num at logLower
  have argumentLe : 200 / H ≤ Real.log (21 / 20 : ℝ) := by
    calc
      _ ≤ (1 / 21 : ℝ) := (div_le_iff₀ hPos).mpr (by linarith)
      _ ≤ _ := by convert logLower using 1
  calc
    _ ≤ Real.exp (Real.log (21 / 20 : ℝ)) := Real.exp_le_exp.mpr argumentLe
    _ = _ := Real.exp_log (by norm_num)

/-- Trade the exponential tilt in (u^2/(1+u^2)) for a decrease in the
power-kernel precision, using (1-y^{-1} \le \log y). -/
theorem tiltedTerm_le_powerKernel {H a l : ℝ}
    (aNonnegative : 0 ≤ a) (lNonnegative : 0 ≤ l) (u : ℝ) :
    (1 + u ^ 2) ^ (-H / 2) * Real.exp (-(a * l) / (1 + u ^ 2)) ≤
      Real.exp (-(a * l)) * powerKernel ((H - 2 * a * l) / 2) u := by
  let y := 1 + u ^ 2
  have yPos : 0 < y := by dsimp only [y]; positivity
  have correction := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos yPos)
    (mul_nonneg aNonnegative lNonnegative)
  change y ^ (-H / 2) * Real.exp (-(a * l) / y) ≤
    Real.exp (-(a * l)) * y ^ (-((H - 2 * a * l) / 2))
  rw [Real.rpow_def_of_pos yPos, Real.rpow_def_of_pos yPos, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ = -(a * l) + Real.log y * (-H / 2) + (a * l) * (1 - y⁻¹) := by ring
    _ ≤ _ := by nlinarith only [correction]

/-- Reducing the precision by (2al) costs at most (e^{10l/H}) in
the normalization, uniformly over (0≤l≤0.4H) and (a≤1.05). -/
theorem shifted_normalization_factor_le {H a l : ℝ}
    (hLarge : 8192 ≤ H) (aUpper : a ≤ 21 / 20)
    (lNonnegative : 0 ≤ l) (lUpper : l ≤ (2 / 5 : ℝ) * H) :
    2 < H - 2 * a * l ∧
    Real.sqrt (H / (H - 2 * a * l - 2)) ≤
      Real.sqrt (H / (H - 2)) * Real.exp (10 * l / H) := by
  let D := H - 2 * a * l - 2
  have hPos : 0 < H := by linarith
  have hPrev : 0 < H - 2 := by linarith
  have penaltyUpper : 2 * a * l ≤ (21 / 25 : ℝ) * H := by
    have step := mul_le_mul_of_nonneg_right aUpper lNonnegative
    linarith only [step, lUpper]
  have margin : H / 8 ≤ D := by dsimp only [D]; linarith only [penaltyUpper, hLarge]
  have dPos : 0 < D := by linarith
  refine ⟨by dsimp only [D] at dPos; linarith, ?_⟩
  have scaleEq :
      Real.sqrt (H / D) =
        Real.sqrt (H / (H - 2)) * Real.sqrt ((D / (H - 2))⁻¹) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [dPos.ne', hPrev.ne']
  have ratioPos : 0 < D / (H - 2) := div_pos dPos hPrev
  have squareRootEq :
      Real.sqrt ((D / (H - 2))⁻¹) = Real.exp (-(Real.log (D / (H - 2))) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_eq_inv_rpow, Real.rpow_def_of_pos ratioPos]
    congr 1
    ring
  have halfLogLe :
      -(Real.log (D / (H - 2))) / 2 ≤ a * l / D := by
    have logLe := Real.one_sub_inv_le_log_of_pos ratioPos
    have identity : -(1 - (D / (H - 2))⁻¹) / 2 = a * l / D := by
      field_simp [dPos.ne', hPrev.ne']
      dsimp only [D]
      ring
    linarith only [logLe, identity]
  have expArgLe : a * l / D ≤ 10 * l / H := by
    rw [div_le_div_iff₀ dPos hPos]
    have scaleLe : a * H ≤ 10 * D := by
      have upper := mul_le_mul_of_nonneg_right aUpper hPos.le
      linarith only [upper, margin, hPos]
    nlinarith only [mul_le_mul_of_nonneg_right scaleLe lNonnegative]
  change Real.sqrt (H / D) ≤ _
  rw [scaleEq, squareRootEq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (halfLogLe.trans expArgLe))
    (Real.sqrt_nonneg _)

/-- The exact low-energy bound used in the source summation, obtained
without replacing the specific (200), (190), or (2/5) constants. -/
theorem lowEnergy_term_integral_le {H l : ℝ} (hLarge : 8192 ≤ H)
    (lNonnegative : 0 ≤ l) (lUpper : l ≤ (2 / 5 : ℝ) * H) :
    Real.sqrt (H / (2 * Real.pi)) *
      (∫ u : ℝ in (-1 : ℝ)..1, (1 + u ^ 2) ^ (-H / 2) *
        Real.exp (-(Real.exp (200 / H) * l) / (1 + u ^ 2))) ≤
      Real.sqrt (H / (H - 2)) * Real.exp (-l - 190 * l / H) := by
  let a := Real.exp (200 / H)
  let Q := H - 2 * a * l
  let term : ℝ → ℝ := fun u =>
    (1 + u ^ 2) ^ (-H / 2) * Real.exp (-(a * l) / (1 + u ^ 2))
  let major : ℝ → ℝ := fun u => Real.exp (-(a * l)) * powerKernel (Q / 2) u
  have hPos : 0 < H := by linarith
  have aPos : 0 < a := Real.exp_pos _
  have scale := lowScale_control hLarge
  have shift := shifted_normalization_factor_le hLarge scale.2 lNonnegative lUpper
  have qTwo : 2 < Q := shift.1
  have qPos : 0 < Q := by linarith
  have kernelIntegrable := (powerKernel_integral (show (1 / 2 : ℝ) < Q / 2 by linarith)).1
  have majorIntegrable : Integrable major := kernelIntegrable.const_mul _
  have termContinuous : Continuous term := by
    have yContinuous : Continuous fun u : ℝ => 1 + u ^ 2 := by fun_prop
    have yPos (u : ℝ) : 0 < 1 + u ^ 2 := by positivity
    exact (yContinuous.rpow_const (fun u => Or.inl (yPos u).ne')).mul
      (Real.continuous_exp.comp (continuous_const.div yContinuous fun u => (yPos u).ne'))
  have termLe (u : ℝ) : term u ≤ major u := tiltedTerm_le_powerKernel aPos.le lNonnegative u
  have termIntegralLe :
      (∫ u : ℝ in (-1 : ℝ)..1, term u) ≤ ∫ u : ℝ, major u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    calc
      _ ≤ ∫ u : ℝ in Ioc (-1 : ℝ) 1, major u :=
        integral_mono_ae ((termContinuous.intervalIntegrable (-1) 1).1)
          majorIntegrable.integrableOn (ae_of_all _ termLe)
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun u => by unfold major powerKernel; positivity) majorIntegrable
  have normalFactor :
      Real.sqrt (H / (2 * Real.pi)) =
        Real.sqrt (H / Q) * Real.sqrt (Q / (2 * Real.pi)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [qPos.ne', Real.pi_ne_zero]
  have cancelQ :
      Real.sqrt (H / Q) * Real.sqrt (Q / (Q - 2)) = Real.sqrt (H / (Q - 2)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [qPos.ne', (sub_pos.mpr qTwo).ne']
  have normalBound :
      Real.sqrt (Q / (2 * Real.pi)) * (∫ u : ℝ, powerKernel (Q / 2) u) ≤
        Real.sqrt (Q / (Q - 2)) := by
    simpa only [powerKernel, neg_div] using central_normalization_le qTwo
  have exponentLe : -(a * l) + 10 * l / H ≤ -l - 190 * l / H := by
    have expand := mul_le_mul_of_nonneg_right scale.1 lNonnegative
    change (1 + 200 / H) * l ≤ a * l at expand
    calc
      _ ≤ -((1 + 200 / H) * l) + 10 * l / H := by linarith only [expand]
      _ = _ := by ring
  change Real.sqrt (H / (2 * Real.pi)) * (∫ u : ℝ in (-1 : ℝ)..1, term u) ≤ _
  calc
    _ ≤ Real.sqrt (H / (2 * Real.pi)) * (∫ u : ℝ, major u) :=
      mul_le_mul_of_nonneg_left termIntegralLe (Real.sqrt_nonneg _)
    _ = Real.exp (-(a * l)) *
          (Real.sqrt (H / Q) * (Real.sqrt (Q / (2 * Real.pi)) *
            ∫ u : ℝ, powerKernel (Q / 2) u)) := by
      dsimp only [major]
      rw [integral_const_mul, normalFactor]
      ring
    _ ≤ Real.exp (-(a * l)) * Real.sqrt (H / (Q - 2)) := by
      rw [← cancelQ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left normalBound (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
    _ ≤ Real.exp (-(a * l)) * (Real.sqrt (H / (H - 2)) * Real.exp (10 * l / H)) :=
      mul_le_mul_of_nonneg_left shift.2 (Real.exp_nonneg _)
    _ = Real.sqrt (H / (H - 2)) * Real.exp (-(a * l) + 10 * l / H) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponentLe) (Real.sqrt_nonneg _)

end KiwiLean.R189.CentralPowerKernel
