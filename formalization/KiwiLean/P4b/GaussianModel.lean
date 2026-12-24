import KiwiLean.P4b.Orthant
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Integral.Prod

/-! Canonical centered laws on real finite coordinate spaces. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (ι → ℝ)} {A B : ι → ι → ℝ} {μ ν : Measure (ι → ℝ)}

structure Centered (μ : Measure (ι → ℝ)) (A : ι → ι → ℝ) : Prop where
  law : HasGaussianLaw id μ
  mean : ∀ i, ∫ x, x i ∂μ = 0
  covar : ∀ i j, cov[fun x ↦ x i,fun x ↦ x j; μ] = A i j

omit [Fintype ι] in
theorem centered_map (hX : HasGaussianLaw X P) (hc : ∀ i, ∫ ω, X ω i ∂P = 0)
    (hA : ∀ i j, cov[fun ω ↦ X ω i,fun ω ↦ X ω j; P] = A i j) :
    Centered (P.map X) A := by
  refine ⟨⟨aemeasurable_id, by rw [Measure.map_id]; exact hX.isGaussian_map⟩,?_,?_⟩
  · intro i
    rw [integral_map hX.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    exact hc i
  · intro i j
    rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hX.aemeasurable]
    exact hA i j

lemma Centered.lp (h : Centered μ A) (i : ι) : MemLp (fun x ↦ x i) 2 μ :=
  (h.law.map_fun (.proj i)).memLp_two

lemma Centered.int (h : Centered μ A) (i : ι) : Integrable (fun x ↦ x i) μ :=
  (h.law.map_fun (.proj i)).integrable

theorem Centered.linear_mgf (h : Centered μ A) (w : ι → ℝ) (t : ℝ) :
    mgf (fun x ↦ ∑ i, w i * x i) μ t =
      exp ((∑ i, ∑ j, w i * w j * A i j) * t ^ 2 / 2) := by
  let := h.law.isProbabilityMeasure
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ i, w i • ContinuousLinearMap.proj i
  have he : ⇑L = fun x ↦ ∑ i, w i * x i := by
    funext x
    simp [L]
  have hg : HasGaussianLaw (fun x ↦ ∑ i, w i * x i) μ := by
    rw [← he]
    exact h.law.map_fun L
  have hm : (∫ x, ∑ i, w i * x i ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (h.int i).const_mul _)]
    simp [integral_const_mul,h.mean]
  have hl (i : ι) : MemLp (fun x ↦ w i * x i) 2 μ := (h.lp i).const_mul _
  have hv : Var[fun x ↦ ∑ i, w i * x i; μ] = ∑ i, ∑ j, w i * w j * A i j := by
    rw [← covariance_self hg.aemeasurable,covariance_fun_sum_fun_sum hl hl]
    simp only [covariance_const_mul_left,covariance_const_mul_right,h.covar,mul_assoc,mul_left_comm]
  have hr := mgf_gaussianReal ⟨hg.aemeasurable,hg.map_eq_gaussianReal⟩ t
  rwa [hm,zero_mul,zero_add,Real.coe_toNNReal _ (variance_nonneg _ _),hv] at hr

#print axioms centered_map
#print axioms Centered.linear_mgf
end
end KiwiLean.P4b.Gauss
