import KiwiLean.S0003.BallChartDensityRead
/-! Genuine reverse direction for chart Poincaré: the physical squared
mass is at most the ordinary Haar mass times the upper Jacobian bound.
This complements the opposite Jacobian direction for Dirichlet energy. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory
open scoped ENNReal NNReal
variable {H X:Type*} [MeasurableSpace H] [MeasurableSpace X]

theorem chart_upper_mass (μ:Measure H) (ξ:Measure X) (φ:H→X) (φm:Measurable φ)
    (J:H→ℝ≥0∞) (j:ℝ≥0) (high:∀ᵐx ∂μ,J x≤(j:ℝ≥0∞))
    (chart:ξ≤(μ.withDensity J).map φ) (g:X→ℝ) (gm:Measurable g) (gi:Integrable (g ∘ φ) μ)
    (g0:∀x,0≤g x):
    (∫x,g x ∂ξ)≤(j:ℝ)*(∫x,g (φ x) ∂μ) :=by
  have H:=Measure.map_mono (withDensity_mono high) φm
  rw [withDensity_const,Measure.map_smul _ φm.aemeasurable] at H
  have push:ξ≤j • μ.map φ:=chart.trans H
  have I:Integrable g (μ.map φ):=(integrable_map_measure gm.aestronglyMeasurable φm.aemeasurable).mpr gi
  have bound:=integral_mono_measure push (Filter.Eventually.of_forall g0) I.smul_measure_nnreal
  simpa only [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,integral_map φm.aemeasurable I.aestronglyMeasurable] using bound

#print axioms chart_upper_mass
end KiwiLean.S0003
