import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Gaussian main arc and the integrable single-factor tail

This is the analytic assembly in §9, after the array has been centered and
the main arc scaled by its standard deviation. Pointwise Gaussian convergence
and the two envelopes are explicit inputs.
-/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace KiwiLean.R404

theorem reservoir_gaussian_main_arc (F : ℕ → ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hMeas : ∀ k, AEStronglyMeasurable (F k))
    (hBound : ∀ k z, ‖F k z‖ ≤ Real.exp (-c*z^2))
    (hLocal : ∀ z, Tendsto (fun k => F k z) atTop (𝓝 (Real.exp (-(1/2:ℝ)*z^2)))) :
    Tendsto (fun k => ∫ z, F k z) atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
  have H := tendsto_integral_of_dominated_convergence (fun z : ℝ => Real.exp (-c*z^2))
    hMeas (integrable_exp_neg_mul_sq hc) (fun k => ae_of_all _ (hBound k)) (ae_of_all _ hLocal)
  rw [integral_gaussian] at H
  rw [show Real.pi/(1/2:ℝ) = 2*Real.pi by ring] at H
  exact H

theorem reservoir_integrable_tail (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (hg : Integrable g)
    {C q : ℝ} (_hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (hMeas : ∀ k, AEStronglyMeasurable (F k))
    (hBound : ∀ k z, ‖F k z‖ ≤ (C * (k:ℝ) * q^k) * ‖g z‖) :
    Tendsto (fun k => ∫ z, F k z) atTop (𝓝 0) := by
  have hi (k : ℕ) : Integrable (F k) :=
    ((hg.norm).const_mul (C*(k:ℝ)*q^k)).mono' (hMeas k) (ae_of_all _ (hBound k))
  have hnorm (k : ℕ) : ‖∫ z, F k z‖ ≤ C * ((k:ℝ)*q^k) * ∫ z, ‖g z‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have H := integral_mono (hi k).norm ((hg.norm).const_mul (C*(k:ℝ)*q^k)) (hBound k)
    rw [integral_const_mul] at H
    simpa only [mul_assoc] using H
  have hgeom := tendsto_self_mul_const_pow_of_lt_one hq hq1
  have hzero : Tendsto (fun k : ℕ => C * ((k:ℝ)*q^k) * ∫ z, ‖g z‖) atTop (𝓝 0) := by
    simpa using (hgeom.const_mul C).mul tendsto_const_nhds
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) hnorm hzero

theorem reservoir_fourier_mass_limit (main tail : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hg : Integrable g) {c C q : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hm : ∀ k, AEStronglyMeasurable (main k)) (ht : ∀ k, AEStronglyMeasurable (tail k))
    (hb : ∀ k z, ‖main k z‖ ≤ Real.exp (-c*z^2))
    (he : ∀ k z, ‖tail k z‖ ≤ (C*(k:ℝ)*q^k)*‖g z‖)
    (hLocal : ∀ z, Tendsto (fun k => main k z) atTop (𝓝 (Real.exp (-(1/2:ℝ)*z^2)))) :
    Tendsto (fun k => (∫ z, main k z) + ∫ z, tail k z) atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
  simpa only [add_zero] using
    (reservoir_gaussian_main_arc main hc hm hb hLocal).add
      (reservoir_integrable_tail tail g hg hC hq hq1 ht he)

#print axioms reservoir_gaussian_main_arc
#print axioms reservoir_integrable_tail
#print axioms reservoir_fourier_mass_limit

end KiwiLean.R404
