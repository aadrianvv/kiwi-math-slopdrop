import KiwiLean.R007.OriginalSizePrice

/-! A bounded nonnegative triangular observable on the literal Durfee side
can be integrated at the exact integer-size saddle. Integrability is
required only eventually, and the varying centered index is not replaced
by an independent side. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal NNReal Topology

theorem central_observable_mixture (F:ℕ→ℕ→ℝ) (f:ℝ→ℝ)(non:∀n d,0≤F n d)
    {K:ℝ}(cap:∀ᶠ n in atTop,∀d,F n d≤K)
    (test:∀x:ℝ,Tendsto (fun n=>F n (indexedSide (temperature n) x)) atTop (𝓝 (f x))):
    Tendsto (fun n=>∑'d:ℕ,(sideLaw (originalTilt n)).real {d}*F n d)
      atTop (𝓝 (∫x:ℝ,sideDensity x*f x)):=by
  let G:=fun n x=>F n (indexedSide (temperature n) x)
  let D:=fun n x=>dequantized (temperature n) (temperature_pos n) x
  have B:∀ᶠ n in atTop,∀ᵐx ∂(volume:Measure ℝ), ‖G n x‖≤K:=by
    filter_upwards [cap] with n hn
    exact ae_of_all _ fun x=>by rw[Real.norm_of_nonneg (non n _)];exact hn _
  have M(n:ℕ):AEStronglyMeasurable (G n) (volume:Measure ℝ):=
    ((measurable_of_countable (F n)).comp (indexedSide_meas _)).aestronglyMeasurable
  have I:Integrable sideDensity (volume:Measure ℝ):=
    Integrable.of_integral_ne_zero (by rw [sideDensity_integral];norm_num)
  apply (moving_weighted_density D sideDensity (fun n=>dequantized_integrable _) I
       (actual_durfee_L1 _ temperature_pos temperature_large) G f M (ae_of_all _ test) B).congr'
  filter_upwards [cap] with n hn
  exact dequantized_test_integral _ _ (non n) hn

#print axioms central_observable_mixture
end KiwiLean.R007.SideCLT
