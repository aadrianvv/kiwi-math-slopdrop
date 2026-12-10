module

public import KiwiLean.Wave36_4Support.Wave36_4Tagged
public import KiwiLean.Wave36_4Support.Wave36_4Means

@[expose] public section

open scoped ENNReal
open Filter MeasureTheory Set Real
namespace KiwiLean.Wave36_4

theorem integrable_of_exp_survival_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (hN : 0 ≤ᵐ[μ] X)
    (hT : ∀ t : ℝ, 0 < t → μ.real {ω | t < X ω} ≤ exp (-t)) :
    Integrable X μ := by
  refine ⟨hX.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hN).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt μ hN hX]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (integrableOn_exp_neg_Ioi 0).setLIntegral_lt_top
  filter_upwards [ae_restrict_mem₀ (μ := volume) measurableSet_Ioi.nullMeasurableSet] with t ht
  have H := ENNReal.ofReal_le_ofReal (hT t ht)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using H

theorem exp_survivor_integral (a : ℝ) :
    (∫ t in Ioi a, exp (-t)) = exp (-a) := by
  simpa using (integral_exp_mul_Ioi (a := -1) (by norm_num) a)

theorem rightmost_survival {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R Y : Ω → ℝ} (hPos : ∀ᵐ ω ∂μ, 0 < Y ω)
    (hJoint : ∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | R ω ∈ A ∧ y < Y ω} =
        ∫ r in A ∩ Ioi 0, exp (-r) * exp (-((1+r)*y))) :
    ∀ a : ℝ, 0 ≤ a → μ.real {ω | a < R ω} = exp (-a) := by
  intro a ha
  have HE : {ω | a < R ω} =ᵐ[μ] {ω | R ω ∈ Ioi a ∧ 0 < Y ω} := by
    filter_upwards [hPos] with ω hw
    exact propext ⟨fun h => ⟨h,hw⟩, And.left⟩
  rw [measureReal_congr HE,hJoint 0 le_rfl (Ioi a) measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi ha)]
  simpa only [mul_zero,neg_zero,exp_zero,mul_one] using exp_survivor_integral a

theorem rightmost_mean_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → ℝ} (hR : Integrable R μ) (hNonneg : 0 ≤ᵐ[μ] R)
    (h : ∀ a : ℝ, 0 ≤ a → μ.real {ω | a < R ω} = exp (-a)) :
    (∫ ω, R ω ∂μ) = 1 := by
  rw [hR.integral_eq_integral_meas_lt hNonneg]
  convert exp_survivor_integral 0 using 1
  · exact setIntegral_congr_fun measurableSet_Ioi (fun a ha => h a ha.le)
  · simp

#print axioms integrable_of_exp_survival_le
#print axioms rightmost_mean_one
end KiwiLean.Wave36_4
