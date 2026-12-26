import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
/-! Read genuine local chart integrals against an unweighted reference
measure from the actual physical Jacobian.  This uses no injectivity
postulate for test functions and charges the inverse Jacobian only once. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory
open scoped NNReal ENNReal
variable {H X:Type*} [MeasurableSpace H] [MeasurableSpace X]

theorem chart_jacobian_push (μ:Measure H) (ξ:Measure X) (φ:H→X) (φm:Measurable φ)
    (J:H→ℝ≥0∞) (j:ℝ≥0) (jp:0<j) (low:∀ᵐx ∂μ,(j:ℝ≥0∞)≤J x)
    (chart:(μ.withDensity J).map φ≤ξ) : μ.map φ≤j⁻¹ • ξ := by
  have sm : j • μ.map φ ≤ ξ := by
    have H := Measure.map_mono (withDensity_mono low) φm
    rw [withDensity_const,Measure.map_smul _ φm.aemeasurable] at H
    exact H.trans chart
  calc
    μ.map φ = j⁻¹ • (j • μ.map φ) := by rw [smul_smul, inv_mul_cancel₀ jp.ne',one_smul]
    _ ≤ j⁻¹ • ξ := by
      intro A
      change ((j⁻¹:ℝ≥0):ℝ≥0∞)*((j • μ.map φ) A) ≤ ((j⁻¹:ℝ≥0):ℝ≥0∞)*(ξ A)
      exact mul_le_mul_right (sm A) _

/-- Restricting to a smaller coordinate subregion costs only its real
physical image even if the outer chart collar overlaps every other one. -/
theorem chart_jacobian_restrict (μ:Measure H) (ξ:Measure X) (φ:H→X) (φm:Measurable φ)
    (J:H→ℝ≥0∞) {U V:Set H} {m:Set X} (um:MeasurableSet U) (vm:MeasurableSet V)
    (mm:MeasurableSet m) (sub:U⊆V) (pr:Set.MapsTo φ U m)
    (big:((μ.restrict V).withDensity J).map φ≤ξ) :
    ((μ.restrict U).withDensity J).map φ≤ξ.restrict m := by
  rw [←restrict_withDensity um J]
  rw [←restrict_withDensity vm J] at big
  have sm: U⊆φ ⁻¹' m ∩ V:=fun _ hx=>⟨pr hx,sub hx⟩
  have a:=Measure.map_mono (Measure.restrict_mono_set (μ.withDensity J) sm) φm
  have b:=Measure.restrict_mono_measure big m
  rw [Measure.restrict_map φm mm,Measure.restrict_restrict (φm mm)] at b
  exact a.trans b

/-- If the pulled density of the target dominates the original chart
Jacobian from below, and a pulled-back energy is ≤ Q times the original
density pointwise, its full integral costs at most Q/j. -/
theorem chart_density_read (μ:Measure H) (ξ:Measure X) (φ:H→X) (φm:Measurable φ)
    (J:H→ℝ≥0∞) (j:ℝ≥0) (jp:0<j) (low:∀ᵐx ∂μ,(j:ℝ≥0∞)≤J x)
    (chart:(μ.withDensity J).map φ≤ξ) (v:H→ℝ) (vi:Integrable v μ)
    (g:X→ℝ) (gi:Integrable g ξ) (g0:∀x,0≤g x) {Q:ℝ} (q0:0≤Q)
    (dom:∀ᵐx ∂μ,v x≤Q*g (φ x)) :
    (∫x,v x ∂μ)≤(Q/(j:ℝ))*(∫p,g p ∂ξ) := by
  have push:=chart_jacobian_push μ ξ φ φm J j jp low chart
  have gg:Integrable g (j⁻¹ • ξ):=gi.smul_measure_nnreal
  have use:Integrable g (μ.map φ):=gg.mono_measure push
  have pull:Integrable (g ∘ φ) μ:=use.comp_measurable φm
  have s:=integral_mono_ae vi (pull.const_mul Q) dom
  have K:(∫x,g (φ x) ∂μ) ≤ (j⁻¹:ℝ≥0) • ∫p,g p ∂ξ := by
    rw [←integral_map φm.aemeasurable use.aestronglyMeasurable,←integral_smul_nnreal_measure]
    exact integral_mono_measure push (Filter.Eventually.of_forall g0) gg
  calc
    _ ≤ Q*(∫x,g (φ x) ∂μ) := by simpa only [integral_const_mul,Function.comp_apply] using s
    _ ≤ Q*((j⁻¹:ℝ≥0) • ∫p,g p ∂ξ) := mul_le_mul_of_nonneg_left K q0
    _ = _ := by simp only [NNReal.smul_def,smul_eq_mul,NNReal.coe_inv,div_eq_mul_inv,mul_assoc]

#print axioms chart_jacobian_push
#print axioms chart_jacobian_restrict
#print axioms chart_density_read
end KiwiLean.S0003
