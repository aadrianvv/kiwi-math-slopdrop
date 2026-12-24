import KiwiLean.R404.Dec24ShapePairEvalContinuous
import KiwiLean.R404.Dec24ShapeClusterMassSupport

/-! K1613, §3: transfer every nonnegative bounded continuous joint
spatial test to the genuine weak shape limit under a deterministic
mass cap. The joint test need not be a separable product. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem shapePairTest_expectation_tendsto {P : ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    {Q : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))} (weak : Tendsto P atTop (𝓝 Q))
    {C : ℝ≥0} (capP : ∀ᶠ n in atTop, ∀ᵐ μ ∂(P n:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C)
    (capQ : ∀ᵐ μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C)
    (h : BoundedContinuousFunction ((ℝ×ℝ)×(ℝ×ℝ)) ℝ) (hn : ∀ z, 0≤h z) :
    Tendsto (fun n => ∫ μ, Shape.pairEval h μ ∂(P n:Measure (FiniteMeasure (ℝ×ℝ)))) atTop
      (𝓝 (∫ μ, Shape.pairEval h μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))))) := by
  let B := (C:ℝ)^2*‖h‖
  have b0 : 0≤B := by dsimp [B]; positivity
  have nn (μ : FiniteMeasure (ℝ×ℝ)) : 0≤Shape.pairEval h μ := integral_nonneg hn
  let f : BoundedContinuousFunction (FiniteMeasure (ℝ×ℝ)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun μ => min B (Shape.pairEval h μ))
      (continuous_const.min (Shape.continuous_pairEval h)) B
      (fun μ => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min b0 (nn μ))]; exact min_le_left _ _)
  have eq (μ : FiniteMeasure (ℝ×ℝ)) (hμ : μ.mass≤C) : f μ=Shape.pairEval h μ := by
    change min B (Shape.pairEval h μ)=_
    apply min_eq_right
    exact (le_abs_self _).trans ((Shape.pairEval_norm_le h μ).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr hμ) 2) (norm_nonneg _)))
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak) f
  rw [integral_congr_ae (capQ.mono eq)] at H
  exact H.congr' (capP.mono fun n hP => integral_congr_ae (hP.mono eq))

theorem shapePairTest_limit_upper {P : ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    {Q : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))} (weak : Tendsto P atTop (𝓝 Q))
    {C : ℝ≥0} (capP : ∀ᶠ n in atTop, ∀ᵐ μ ∂(P n:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C)
    (capQ : ∀ᵐ μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C)
    (h : BoundedContinuousFunction ((ℝ×ℝ)×(ℝ×ℝ)) ℝ) (hn : ∀ z, 0≤h z) {B : ℝ}
    (upper : ∀ᶠ n in atTop, (∫ μ, Shape.pairEval h μ ∂(P n:Measure (FiniteMeasure (ℝ×ℝ))))≤B) :
    (∫ μ, Shape.pairEval h μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))))≤B :=
  le_of_tendsto (shapePairTest_expectation_tendsto weak capP capQ h hn) upper

#print axioms shapePairTest_limit_upper
end KiwiLean.R404.Triangular
end
