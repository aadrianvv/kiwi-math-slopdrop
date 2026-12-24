module

public import KiwiLean.R192.GaussianQuadraticIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Matrix.MeasurableSpace

@[expose] public section

/-! # Gaussian Tonelli step in equation (7), without a moment-finiteness assumption -/

namespace KiwiLean.R192.GaussianLaplaceMixture

open Matrix MeasureTheory GaussianQuadraticIntegral
open scoped ENNReal
noncomputable section
variable {n : ℕ}

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

theorem measurable_quadratic_comp {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → Euclidean n} {S : Ω → Mat n}
    (hx : Measurable x) (hS : Measurable S) :
    Measurable (fun ω => quadratic (S ω) (x ω)) := by
  simp only [quadratic_eq_dot, dotProduct, Matrix.mulVec]
  have hx' (i : Fin n) : Measurable (fun ω => (WithLp.ofLp (x ω)) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp hx
  apply Finset.measurable_sum
  intro i _
  apply (hx' i).mul
  apply Finset.measurable_sum
  intro j _
  exact (hS.eval_matrix (i := i) (j := j)).mul (hx' j)

set_option maxHeartbeats 650000 in
theorem gaussian_tonelli_of_laplace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Ω → Mat n) (hS : Measurable S) (positive : ∀ᵐ ω ∂μ, (S ω).PosDef)
    (F : Euclidean n → ℝ)
    (laplace : ∀ x : Euclidean n, (∫ ω, Real.exp (-(quadratic (S ω) x)) ∂μ) = Real.exp (-(F x))) :
    (∫⁻ x : Euclidean n, ENNReal.ofReal (Real.exp (-(F x)))) =
      ∫⁻ ω, ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (S ω).det) ∂μ := by
  have measurableJoint : Measurable (fun p : Euclidean n × Ω =>
      ENNReal.ofReal (Real.exp (-(quadratic (S p.2) p.1)))) := by
    have mq : Measurable (fun p : Euclidean n × Ω => quadratic (S p.2) p.1) :=
      measurable_quadratic_comp measurable_fst (hS.comp measurable_snd)
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp mq.neg)
  have int (x : Euclidean n) : Integrable (fun ω => Real.exp (-(quadratic (S ω) x))) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · have mq : Measurable (fun ω : Ω => quadratic (S ω) x) :=
        measurable_quadratic_comp measurable_const hS
      exact (Real.measurable_exp.comp mq.neg).aestronglyMeasurable
    · filter_upwards [positive] with ω hw
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      apply neg_nonpos.mpr
      rw [quadratic_eq_dot]
      simpa only [star_trivial] using hw.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  have lin (x : Euclidean n) : (∫⁻ ω, ENNReal.ofReal (Real.exp (-(quadratic (S ω) x))) ∂μ) =
      ENNReal.ofReal (Real.exp (-(F x))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (int x)
      (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)), laplace]
  simp_rw [← lin]
  rw [lintegral_lintegral_swap measurableJoint.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [positive] with ω hw
  exact lintegral_positive_quadratic (S ω) hw

end
end KiwiLean.R192.GaussianLaplaceMixture
