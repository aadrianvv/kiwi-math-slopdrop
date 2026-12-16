import KiwiLean.R403SweepStrips

/-!
# R403 §6: net first-order prism contribution

Measure both prisms in the common chart. Trimming and contraction have
no effect on the limiting area. Balance at the two supporting sections
therefore cancels the entire first-order coefficient.
-/

set_option autoImplicit false
open MeasureTheory Set Module Filter Topology Metric
open scoped ENNReal Pointwise

noncomputable section
namespace KiwiLean.R403.SweepDirection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (D : SweepDirection K)
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} {R t : ℝ}

/-- The net rate of swept volume in this direction. -/
def rate (H : ι → SweepDirection K) (i : ι) (R t : ℝ) : ℝ :=
  D.chartFactor μ * (D.tangentMeasure.real (D.outerBase R t) -
    D.shrink t ^ finrank ℝ D.f.ker * D.tangentMeasure.real (D.innerBase H i t))

theorem rate_limit [Fintype ι] (hK : IsCompact K) (hb : BalancedSections K)
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (H : ι → SweepDirection K) (i : ι)
    (hd : ∀ j, j ≠ i → (H j).f ≠ D.f) :
    Tendsto (D.rate μ H i R) (𝓝[>] 0) (𝓝 0) := by
  have he : D.tangentMeasure.real (D.faceBase D.p) =
      D.tangentMeasure.real (D.faceBase D.q) :=
    congrArg ENNReal.toReal (hb D.f D.ne_zero D.p D.low D.q D.high D.min D.max D.tangentMeasure)
  have hl := ((D.outer_limit hK hR).sub ((D.shrink_limit.pow (finrank ℝ D.f.ker)).mul
    (D.inner_limit hK H i hd))).const_mul (D.chartFactor μ)
  simp only [he,one_pow,one_mul,sub_self,mul_zero] at hl
  exact hl

omit [μ.IsAddHaarMeasure] in
theorem lost_measurable (hK : IsCompact K) (H : ι → SweepDirection K) (i : ι) :
    MeasurableSet (D.lostPrism H i t) :=
  D.measurable_prism ((D.inner_compact hK H i t).smul _).measurableSet measurableSet_Ioo

theorem rate_mul (hK : IsCompact K) (H : ι → SweepDirection K) (i : ι) (R : ℝ)
    (ht : 0 < t) (ht' : t ≤ (D.f D.q - D.f D.p)/2) :
    μ.real (D.gainedPrism R t) - μ.real (D.lostPrism H i t) = D.rate μ H i R t * t := by
  have hα : 0 ≤ D.shrink t := by linarith [(D.shrink_bounds ht ht').1]
  have hs : D.tangentMeasure.real (D.shrink t • D.innerBase H i t) =
      D.shrink t ^ finrank ℝ D.f.ker * D.tangentMeasure.real (D.innerBase H i t) := by
    rw [Measure.real_def,Measure.real_def,Measure.addHaar_smul,
      abs_of_nonneg (pow_nonneg hα _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hα _)]
  rw [gainedPrism,lostPrism,D.real_prism μ _ (D.outer_compact R t).measurableSet measurableSet_Icc,
    D.real_prism μ _ ((D.inner_compact hK H i t).smul _).measurableSet measurableSet_Ioo,
    Real.volume_real_Icc,Real.volume_real_Ioo,sub_zero,max_eq_left ht.le,hs,rate]
  ring

end KiwiLean.R403.SweepDirection
