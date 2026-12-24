import KiwiLean.R007.MovingDensityPrice
import KiwiLean.R007.PaddedSidePrice
import KiwiLean.R007.PhysicalFiberEnvelope
/-! Unconditional local asymptotics for the exact ORIGINAL size, to use
as the denominator in the uniform partition probabilities. The
discrete Durfee-side sum is over ALL sides, including microscopic,
odd and arbitrarily large ones. No partition asymptotic is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set KiwiLean.R007.BlockFourier
open scoped ENNReal Topology

def originalScale (n:ℕ):ℝ:=temperature n*sqrt (temperature n)
def originalTilt (n:ℕ):Tilt:=boltzTilt (temperature n) (temperature_pos n)
def fibreWeight (n d:ℕ):ℝ:=originalScale n*(pairLaw (originalTilt n) d).real (sizeFiber n d)
def normalizerPrice:ℝ:=∫x:ℝ,sideDensity x*conditionalPrice x
theorem scale_pos_of_integer (n:ℕ):0<originalScale n:=mul_pos (temperature_pos _) (sqrt_pos.mpr (temperature_pos _))
theorem fibreWeight_nonneg (n d:ℕ):0≤fibreWeight n d:=mul_nonneg (scale_pos_of_integer n).le measureReal_nonneg

theorem original_exact_size_price:
    Tendsto (fun n=>originalScale n*(boltzLaw (originalTilt n)).real (atArea n)) atTop (𝓝 normalizerPrice):=by
  let D:=fun n x=>dequantized (temperature n) (temperature_pos n) x
  let F:=fun n x=>fibreWeight n (indexedSide (temperature n) x)
  obtain ⟨K,K0,B⟩:=scaled_fibre_uniform
  have Kcap:∀ᶠ n in atTop,∀d,fibreWeight n d≤K:=B
  have S (n):AEStronglyMeasurable (F n) (volume:Measure ℝ):=
    ((measurable_of_countable (fibreWeight n)).comp (indexedSide_meas _)).aestronglyMeasurable
  have W:∀ᵐx:ℝ ∂volume,Tendsto (fun n=>F n x) atTop (𝓝 (conditionalPrice x)):=ae_of_all _ fun x=>
    actual_side_price (fun n=>indexedSide (temperature n) x) (indexedSide_loc _ temperature_pos temperature_large x)
  have cb:∀ᶠ n in atTop,∀ᵐx ∂(volume:Measure ℝ), ‖F n x‖≤K:=by
    filter_upwards [Kcap] with n hn
    exact ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (fibreWeight_nonneg _ _)];exact hn _
  have GI:Integrable sideDensity (volume:Measure ℝ):=Integrable.of_integral_ne_zero (by rw [sideDensity_integral];norm_num)
  have E:=moving_weighted_density D sideDensity (fun n=>dequantized_integrable _) GI
      (actual_durfee_L1 _ temperature_pos temperature_large) F conditionalPrice S W cb
  apply E.congr'
  filter_upwards [Kcap] with n hn
  change (∫x:ℝ,dequantized (temperature n) (temperature_pos n) x*fibreWeight n (indexedSide (temperature n) x))=_
  rw [dequantized_test_integral _ _ (fibreWeight_nonneg n) hn,original_side_size_mixture,←tsum_mul_left]
  apply tsum_congr;intro d
  change (sideLaw (originalTilt n)).real {d}*(originalScale n*(pairLaw (originalTilt n) d).real (sizeFiber n d))=
      originalScale n*((sideLaw (originalTilt n)).real {d}*(pairLaw (originalTilt n) d).real (sizeFiber n d))
  ring

#print axioms original_exact_size_price
end KiwiLean.R007.SideCLT
