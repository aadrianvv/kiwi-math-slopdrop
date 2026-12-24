import KiwiLean.R404.Dec24ShapeLawCompactness
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-! K1613, §3: compactly supported nonnegative continuous spatial tests
separate finite spatial Borel measures. Their products are continuous;
on a common mass cap they have explicit finite bounds. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported

abbrev ShapeCompactTest := {φ : (ℝ×ℝ)→ᵇℝ≥0 // HasCompactSupport (φ : (ℝ×ℝ)→ℝ≥0)}

def shapeEval (φ : ShapeCompactTest) : C(FiniteMeasure (ℝ×ℝ),ℝ) :=
  ⟨fun μ => (μ.testAgainstNN φ.val : ℝ),NNReal.continuous_coe.comp (FiniteMeasure.continuous_testAgainstNN_eval φ.val)⟩

theorem shapeEval_eq_integral (φ : ShapeCompactTest) (μ : FiniteMeasure (ℝ×ℝ)) :
    shapeEval φ μ=∫ x, (φ.val x:ℝ) ∂(μ:Measure (ℝ×ℝ)) := by
  have H := congrArg ENNReal.toReal (FiniteMeasure.testAgainstNN_coe_eq (μ := μ) (f := φ.val))
  simpa only [shapeEval,ContinuousMap.coe_mk,ENNReal.coe_toReal,BoundedContinuousFunction.toReal_lintegral_coe_eq_integral] using H

theorem shapeEval_separates (μ ν : FiniteMeasure (ℝ×ℝ)) (h : μ≠ν) :
    ∃ φ : ShapeCompactTest, shapeEval φ μ≠shapeEval φ ν := by
  by_contra hn
  push Not at hn
  apply h
  apply Subtype.ext
  change (μ:Measure (ℝ×ℝ))=(ν:Measure (ℝ×ℝ))
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro φ
  let ψ : ShapeCompactTest := ⟨φ.toBoundedContinuousFunction,φ.hasCompactSupport⟩
  have he := hn ψ
  rwa [shapeEval_eq_integral,shapeEval_eq_integral] at he

theorem shapeEval_nonneg (φ : ShapeCompactTest) (μ : FiniteMeasure (ℝ×ℝ)) : 0≤shapeEval φ μ :=
  NNReal.coe_nonneg _

theorem shapeEval_bound_on_mass (φ : ShapeCompactTest) (C : ℝ≥0) :
    ∃ M≥0, ∀ μ : FiniteMeasure (ℝ×ℝ), μ.mass≤C → |shapeEval φ μ|≤M := by
  let g : (ℝ×ℝ)→ᵇℝ := BoundedContinuousFunction.comp ((↑) : ℝ≥0→ℝ)
    NNReal.isometry_coe.lipschitzWith φ.val
  refine ⟨‖g‖*(C:ℝ),by positivity,?_⟩
  intro μ hμ
  have leq (z : ℝ×ℝ) : φ.val z≤Real.toNNReal ‖g‖ := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (norm_nonneg _)]
    exact (le_abs_self ((φ.val z):ℝ)).trans (g.norm_coe_le_norm z)
  have h := μ.testAgainstNN_mono (g:=BoundedContinuousFunction.const _ (Real.toNNReal ‖g‖)) leq
  rw [FiniteMeasure.testAgainstNN_const] at h
  have B : (μ.testAgainstNN φ.val:ℝ)≤‖g‖*(μ.mass:ℝ) := by
    simpa only [NNReal.coe_mul,Real.coe_toNNReal _ (norm_nonneg _)] using NNReal.coe_le_coe.mpr h
  rw [abs_of_nonneg (shapeEval_nonneg _ _)]
  exact B.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hμ) (norm_nonneg _))

#print axioms shapeEval_separates
#print axioms shapeEval_bound_on_mass
end KiwiLean.R404.Triangular
end
