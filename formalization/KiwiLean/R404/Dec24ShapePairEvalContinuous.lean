import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecificLimits.Normed

/-! K1613, §3: an arbitrary bounded continuous two-point spatial test
has a continuous expectation as a functional of a finite spatial
measure (including zero mass). This makes the genuine diagonal
cutoffs, not just separable products, available under the weak law. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology

variable {E : Type*} [TopologicalSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [Nonempty E]

def pairEval (h : BoundedContinuousFunction (E×E) ℝ) (μ : FiniteMeasure E) : ℝ :=
  ∫ z, h z ∂((μ:Measure E).prod (μ:Measure E))

omit [PseudoMetrizableSpace E] [OpensMeasurableSpace E] in
theorem pairEval_normalize (h : BoundedContinuousFunction (E×E) ℝ) (μ : FiniteMeasure E) :
    pairEval h μ=(μ.mass:ℝ)^2*(∫ z, h z ∂(μ.normalize.prod μ.normalize : Measure (E×E))) := by
  have he : (μ:Measure E)=(μ.mass:ℝ≥0∞) • (μ.normalize:Measure E) := by
    have H := congrArg (fun m : FiniteMeasure E => (m:Measure E)) μ.self_eq_mass_smul_normalize
    rw [FiniteMeasure.toMeasure_smul] at H
    exact H
  have hp : (μ:Measure E).prod (μ:Measure E)=(μ.mass:ℝ≥0∞) • ((μ.mass:ℝ≥0∞) •
      (μ.normalize.prod μ.normalize:Measure (E×E))) := by
    calc
      _ = ((μ.mass:ℝ≥0∞) • (μ.normalize:Measure E)).prod
          ((μ.mass:ℝ≥0∞) • (μ.normalize:Measure E)) := congrArg₂ Measure.prod he he
      _ = _ := by rw [Measure.prod_smul_left,Measure.prod_smul_right]; rfl
  unfold pairEval
  rw [hp,integral_smul_measure,integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,smul_eq_mul]
  ring

omit [PseudoMetrizableSpace E] [OpensMeasurableSpace E] in
theorem pairEval_norm_le (h : BoundedContinuousFunction (E×E) ℝ) (μ : FiniteMeasure E) :
    ‖pairEval h μ‖≤(μ.mass:ℝ)^2*‖h‖ := by
  rw [pairEval_normalize,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H := norm_integral_le_of_norm_le_const (μ := (μ.normalize.prod μ.normalize:Measure (E×E)))
    (f:=h) (C:=‖h‖) (Eventually.of_forall fun x => h.norm_coe_le_norm x)
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] at H
  exact mul_le_mul_of_nonneg_left H (sq_nonneg _)

theorem continuous_pairEval (h : BoundedContinuousFunction (E×E) ℝ) : Continuous (pairEval h) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  by_cases hμ : μ=0
  · subst μ
    have H : Tendsto (fun ν : FiniteMeasure E => (ν.mass:ℝ)^2*‖h‖) (𝓝 0) (𝓝 0) := by
      have H0 := (((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).pow 2).mul_const ‖h‖).tendsto (0:FiniteMeasure E)
      change Tendsto (fun ν : FiniteMeasure E => (ν.mass:ℝ)^2*‖h‖) (𝓝 0)
        (𝓝 (((0:FiniteMeasure E).mass:ℝ)^2*‖h‖)) at H0
      simpa only [FiniteMeasure.zero_mass,NNReal.coe_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul] using H0
    have T := squeeze_zero_norm (pairEval_norm_le h) H
    have hz : pairEval h (0:FiniteMeasure E)=0 := by simp [pairEval]
    simpa only [ContinuousAt,hz] using T
  · have N := FiniteMeasure.tendsto_normalize_of_tendsto (tendsto_id (x := 𝓝 μ)) hμ
    have J := (ProbabilityMeasure.continuous_prod.tendsto (μ.normalize,μ.normalize)).comp (N.prodMk_nhds N)
    have I := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction h).tendsto
      (μ.normalize.prod μ.normalize) |>.comp J
    have M := ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).pow 2).tendsto μ
    have T := M.mul I
    change Tendsto (fun ν : FiniteMeasure E => (ν.mass:ℝ)^2*(∫ z, h z ∂(ν.normalize.prod ν.normalize : Measure (E×E))))
      (𝓝 μ) (𝓝 ((μ.mass:ℝ)^2*(∫ z, h z ∂(μ.normalize.prod μ.normalize : Measure (E×E))))) at T
    simpa only [ContinuousAt,←pairEval_normalize] using T

#print axioms continuous_pairEval
end KiwiLean.R404.Shape
end
