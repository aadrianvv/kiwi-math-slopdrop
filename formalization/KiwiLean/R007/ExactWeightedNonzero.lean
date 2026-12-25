import KiwiLean.R007.ExactWeightedQuarterLaw
import KiwiLean.R007.ExactStationaryLowBox

/-! Any weak limit of the weighted three-coordinate laws has positive
mass. On the favorable low box the damping factor is exactly one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature
open scoped ENNReal NNReal Topology

theorem weighted_quarter_mass_floor (θ : ℝ) (n : ℕ) (lp : 0 < quarterSide (temperature n))
    (R : ℝ) :
    (temperature n)^θ * (earlyLaw (originalTilt n) lp).real
      (lowWingBox (temperature_pos n) (quarterSide (temperature n)) R) ≤
        ((weightedQuarterLaw θ n).mass : ℝ) := by
  let L := quarterSide (temperature n)
  let μ := pairLaw (originalTilt n) L
  let B := lowWingBox (temperature_pos n) L R
  let S := earlyTriple lp ⁻¹' B
  have sm : MeasurableSet S := (measurable_of_countable (earlyTriple lp)) (low_wing_box_meas ..)
  have lower : ENNReal.ofReal ((temperature n)^θ) * μ S ≤
      ((weightedQuarterPair θ n).toMeasure) univ := by
    change _ ≤ (μ.withDensity (quarterDensity θ n)) univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      _ = ∫⁻ _ in S, ENNReal.ofReal ((temperature n)^θ) ∂μ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in S, quarterDensity θ n x ∂μ := by
        apply setLIntegral_mono' sm
        intro x hx
        have h : 0 ≤ cutTolerance lp (contrastRow x) := hx.1
        have pos : 0 ≤ (quarterTriple n x).1 := by
          rw [quarterTriple, dite_eq_left lp]
          exact div_nonneg h (sqrt_nonneg _)
        simp only [quarterDensity,slopeDamping,min_eq_left pos,zero_div,exp_zero,mul_one,le_refl]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have E : (earlyLaw (originalTilt n) lp) B = μ S :=
    Measure.map_apply (measurable_of_countable _) (low_wing_box_meas ..)
  have real := ENNReal.toReal_mono (measure_ne_top (weightedQuarterPair θ n).toMeasure _) lower
  rw [← E, ENNReal.toReal_mul, ENNReal.toReal_ofReal (rpow_nonneg (temperature_pos n).le θ),
    ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] at real
  rw [weightedQuarterLaw,FiniteMeasure.mass, FiniteMeasure.map_apply _
    (measurable_of_countable _) MeasurableSet.univ,preimage_univ]
  exact real

theorem weighted_limit_nonzero {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D) {ν : FiniteMeasure LowTriple}
    (conv : Tendsto (weightedQuarterLaw θ) atTop (𝓝 ν)) : ν ≠ 0 := by
  obtain ⟨R,_,a,ap,early⟩ := stationary_quarter_low_box tp dp stat
  obtain ⟨_,large,_⟩ := quarter_split_asymptotic temperature temperature_pos temperature_large
  have lower : a ≤ (ν.mass : ℝ) := by
    apply ge_of_tendsto (NNReal.tendsto_coe.mpr conv.mass)
    filter_upwards [early,large.eventually_gt_atTop 0] with n hn lp
    exact (hn lp).trans (weighted_quarter_mass_floor θ n lp R)
  rintro rfl
  simp only [FiniteMeasure.zero_mass,NNReal.coe_zero] at lower
  exact ap.not_ge lower

#print axioms weighted_limit_nonzero
end KiwiLean.R007.BlockFourier.MacroBridge
