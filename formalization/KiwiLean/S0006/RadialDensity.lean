import KiwiLean.S0006.RadialCone
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic

/-! Any actual radial probability density over Euclidean volume has the
same direction law as the uniform unit-ball measure, independent of radius. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Metric Set
open scoped ENNReal
set_option linter.unusedSectionVars false

lemma map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {g : X → Y} (hg : Measurable g)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [Measure.map_apply hg hs,withDensity_apply _ (hg hs),withDensity_apply _ hs]
  rw [Measure.restrict_map hg hs,lintegral_map hf hg]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem radialDensity_rect_factor (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (A : Set E) (hA : MeasurableSet A) (B : Set ℝ) (hB : MeasurableSet B) :
    (volume (closedBall (0:E) 1)) *
      ((volume : Measure E).withDensity (f ∘ norm)) (radialDirection ⁻¹' A ∩ norm ⁻¹' B) =
    (volume (radialDirection ⁻¹' A ∩ closedBall (0:E) 1)) *
      ((volume : Measure E).withDensity (f ∘ norm)) (norm ⁻¹' B) := by
  have H := congrArg (fun μ : Measure ℝ => μ.withDensity f) (radialCone_measure_factor A hA)
  simp only [withDensity_smul_measure] at H
  rw [← map_density_comp _ continuous_norm.measurable hf,
      ← map_density_comp _ continuous_norm.measurable hf,
      ← restrict_withDensity (radialDirection_measurable hA)] at H
  have he := congrArg (fun μ : Measure ℝ => μ B) H
  simp only [Measure.smul_apply,smul_eq_mul] at he
  rw [Measure.map_apply continuous_norm.measurable hB,
      Measure.map_apply continuous_norm.measurable hB,
      Measure.restrict_apply (continuous_norm.measurable hB),inter_comm] at he
  exact he

theorem radialDensity_independence_on_rect (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume : Measure E).withDensity (f ∘ norm))]
    (A : Set E) (hA : MeasurableSet A) (B : Set ℝ) (hB : MeasurableSet B) :
    ((volume : Measure E).withDensity (f ∘ norm)) (radialDirection ⁻¹' A ∩ norm ⁻¹' B) =
    ((volume : Measure E).withDensity (f ∘ norm)) (radialDirection ⁻¹' A) *
      ((volume : Measure E).withDensity (f ∘ norm)) (norm ⁻¹' B) := by
  let V := volume (closedBall (0:E) 1)
  let W := volume (radialDirection ⁻¹' A ∩ closedBall (0:E) 1)
  let μ := (volume : Measure E).withDensity (f ∘ norm)
  have hV0 : V≠0 := by
    exact ne_of_gt (measure_closedBall_pos _ _ (by norm_num))
  have hVfin : V≠∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have he := radialDensity_rect_factor f hf A hA univ MeasurableSet.univ
  simp only [preimage_univ,inter_univ,measure_univ,mul_one] at he
  change V*μ (radialDirection ⁻¹' A)=W at he
  have hh := radialDensity_rect_factor f hf A hA B hB
  change V*μ (radialDirection ⁻¹' A ∩ norm ⁻¹' B)=W*μ (norm ⁻¹' B) at hh
  rw [←he, mul_assoc] at hh
  exact (ENNReal.mul_right_inj hV0 hVfin).mp hh

theorem radialDensity_indepFun (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume : Measure E).withDensity (f ∘ norm))] :
    IndepFun (radialDirection : E → E) norm ((volume : Measure E).withDensity (f ∘ norm)) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  exact radialDensity_independence_on_rect f hf A hA B hB

theorem radialDensity_same_direction_law (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure ((volume : Measure E).withDensity (f ∘ norm))]
    [IsProbabilityMeasure ((volume : Measure E).withDensity (g ∘ norm))] :
    ((volume : Measure E).withDensity (f ∘ norm)).map radialDirection =
    ((volume : Measure E).withDensity (g ∘ norm)).map radialDirection := by
  ext A hA
  rw [Measure.map_apply radialDirection_measurable hA,Measure.map_apply radialDirection_measurable hA]
  have hfA := radialDensity_rect_factor f hf A hA univ MeasurableSet.univ
  have hgA := radialDensity_rect_factor g hg A hA univ MeasurableSet.univ
  simp only [preimage_univ,inter_univ,measure_univ,mul_one] at hfA hgA
  have hv : (volume : Measure E) (closedBall 0 1) ≠ 0 :=
    (measure_closedBall_pos volume 0 (by norm_num)).ne'
  have hv' : (volume : Measure E) (closedBall 0 1) ≠ ∞ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  exact (ENNReal.mul_right_inj hv hv').mp (hfA.trans hgA.symm)

#print axioms radialDensity_indepFun
#print axioms radialDensity_same_direction_law
end KiwiLean.S0006
