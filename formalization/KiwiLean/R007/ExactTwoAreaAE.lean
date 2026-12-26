import KiwiLean.R007.ExactTwoAreaOrderUpper

/-!
For the two exact areas we can discard any null set of side parameters.
Nonvanishing on a set of positive measure suffices for strict positivity.
No regularity or integrability assumptions on the limiting kernel are needed.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT PartitionSmooth
open scoped ENNReal NNReal Topology

def JointLocalKernelAE (θ : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), Tendsto
    (fun n => trueScaledPair θ n (indexedSide (temperature n) z.1)
      (indexedSide (temperature n) z.2)) atTop (𝓝 (f z.1 z.2))

theorem JointLocalKernel.ae {θ : ℝ} {f : ℝ → ℝ → ℝ} (h : JointLocalKernel θ f) :
    JointLocalKernelAE θ f := ae_of_all _ fun z => h z.1 z.2

theorem two_area_numerator_ae {θ : ℝ} {f : ℝ → ℝ → ℝ}
    (test : JointLocalKernelAE θ f) (mass : ¬ ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), f z.1 z.2 = 0)
    {k : ℕ} {K : ℝ} (kp : 0 ≤ K) (poly : JointPolynomialBound θ k K) :
    0 < jointAmplitude f ∧
    Tendsto (fun n => twoSideScale θ n * orderedRaw (originalTilt n) n) atTop
      (𝓝 (jointAmplitude f)) := by
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let g := fun z : ℝ × ℝ => sideDensity z.1 * (sideDensity z.2 * f z.1 z.2)
  have lim : ∀ᵐ z ∂μ, Tendsto (fun n => rawGrid θ n z) atTop (𝓝 (g z)) := by
    filter_upwards [test] with z hz
    exact (dequantized_pointwise temperature temperature_pos temperature_large z.1).mul
      ((dequantized_pointwise temperature temperature_pos temperature_large z.2).mul hz)
  obtain ⟨H,ih,cap⟩ := paired_grid_domination θ k kp poly
  have meas (n : ℕ) : AEStronglyMeasurable (rawGrid θ n) μ :=
    (actual_raw_grid_integrable θ n).aestronglyMeasurable
  have nn : 0 ≤ᵐ[μ] g := by
    filter_upwards [lim] with z hz
    exact ge_of_tendsto hz (.of_forall fun n => raw_grid_nonneg θ n z)
  have ig : Integrable g μ := by
    apply ih.mono' (aestronglyMeasurable_of_tendsto_ae atTop meas lim)
    filter_upwards [lim, nn] with z hz zn
    rw [Real.norm_of_nonneg (show 0 ≤ g z from zn)]
    exact le_of_tendsto hz (cap.mono fun n hn => hn z)
  constructor
  · change 0 < ∫ z, g z ∂μ
    refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun zero => mass ?_
    have van := (integral_eq_zero_iff_of_nonneg_ae nn ig).mp zero.symm
    filter_upwards [van] with z hz
    have pos (x : ℝ) : 0 < sideDensity x := by unfold sideDensity; positivity
    change sideDensity z.1 * (sideDensity z.2 * f z.1 z.2) = 0 at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pos z.1).ne')).resolve_left
      (pos z.2).ne'
  · simp_rw [genuine_two_area_integral]
    apply tendsto_integral_filter_of_dominated_convergence H (.of_forall meas) _ ih lim
    filter_upwards [cap] with n hn
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (raw_grid_nonneg θ n z)]
      exact hn z

#print axioms two_area_numerator_ae
end KiwiLean.R007.BlockFourier.Temperature
