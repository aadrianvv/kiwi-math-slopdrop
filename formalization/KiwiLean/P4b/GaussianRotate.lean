import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Integral.Prod

/-! Rotating two copies of the same (possibly singular) Gaussian. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsGaussian μ]

omit [CompleteSpace E] in
private lemma cross_zero (X Y : StrongDual ℝ E) (t : ℝ) :
    cov[fun p ↦ X p.2 - t * X p.1,fun p ↦ Y p.1 + t * Y p.2; μ.prod μ] = 0 := by
  have hx : MemLp X 2 μ := IsGaussian.memLp_dual μ X _ (by simp)
  have hy : MemLp Y 2 μ := IsGaussian.memLp_dual μ Y _ (by simp)
  have hxx : cov[fun p ↦ X p.1,fun p ↦ Y p.1; μ.prod μ] = cov[X,Y;μ] := by
    have hc := covariance_map_fun (μ := μ.prod μ)
      X.continuous.aestronglyMeasurable Y.continuous.aestronglyMeasurable
      measurable_fst.aemeasurable
    simpa using hc.symm
  have hyy : cov[fun p ↦ X p.2,fun p ↦ Y p.2; μ.prod μ] = cov[X,Y;μ] := by
    have hc := covariance_map_fun (μ := μ.prod μ)
      X.continuous.aestronglyMeasurable Y.continuous.aestronglyMeasurable
      measurable_snd.aemeasurable
    simpa using hc.symm
  have hxy := covariance_fst_snd_prod hx hy
  have hyx : cov[fun p ↦ X p.2,fun p ↦ Y p.1; μ.prod μ] = 0 := by
    rw [covariance_comm]
    exact covariance_fst_snd_prod hy hx
  simp only [sub_eq_add_neg,← neg_mul]
  change cov[(fun p ↦ X p.2) + (fun p ↦ -t*X p.1),
    (fun p ↦ Y p.1) + (fun p ↦ t*Y p.2); μ.prod μ] = _
  rw [covariance_add_left (hx.comp_snd μ) ((hx.comp_fst μ).const_mul (-t))
    ((hy.comp_fst μ).add ((hy.comp_snd μ).const_mul t)),
    covariance_add_right (hx.comp_snd μ) (hy.comp_fst μ) ((hy.comp_snd μ).const_mul t),
    covariance_add_right ((hx.comp_fst μ).const_mul (-t)) (hy.comp_fst μ)
      ((hy.comp_snd μ).const_mul t)]
  simp only [covariance_const_mul_left,covariance_const_mul_right,hxx,hyy,hxy,hyx]
  ring

theorem rotate_independent (t : ℝ) :
    IndepFun (fun p : E × E ↦ p.2 - t • p.1) (fun p ↦ p.1 + t • p.2) (μ.prod μ) := by
  let L : E × E →L[ℝ] E := .snd ℝ _ _ - t • ContinuousLinearMap.fst ℝ _ _
  let M : E × E →L[ℝ] E := .fst ℝ _ _ + t • ContinuousLinearMap.snd ℝ _ _
  have hw : HasGaussianLaw id (μ.prod μ) := IsGaussian.hasGaussianLaw_id
  have hj : HasGaussianLaw (fun p : E × E ↦ (p.2 - t • p.1,p.1 + t • p.2)) (μ.prod μ) :=
    hw.map_fun (L.prod M)
  apply hj.indepFun_of_covariance_strongDual
  intro X Y
  simp only [Function.comp_def,map_sub,map_add,map_smul,smul_eq_mul]
  exact cross_zero μ X Y t

#print axioms rotate_independent
end
end KiwiLean.P4b.Gauss
