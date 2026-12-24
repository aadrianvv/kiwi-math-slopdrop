import KiwiLean.P4b.GaussianModel

/-! Independent Gaussian mixtures, including the cross-covariance identity. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
noncomputable section

variable {ι : Type*} [Fintype ι] {A B : ι → ι → ℝ} {μ ν : Measure (ι → ℝ)}

def combine (a b : ℝ) : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  a • ContinuousLinearMap.fst ℝ _ _ + b • ContinuousLinearMap.snd ℝ _ _

omit [Fintype ι] in
lemma combine_apply (a b : ℝ) (p : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    combine a b p i = a * p.1 i + b * p.2 i := rfl

omit [Fintype ι] in
lemma Centered.gaussian (h : Centered μ A) : IsGaussian μ := by
  simpa using h.law.isGaussian_map

theorem Centered.mix_law (h : Centered μ A) (g : Centered ν B) (a b : ℝ) :
    HasGaussianLaw (combine a b) (μ.prod ν) := by
  let := h.gaussian
  let := g.gaussian
  have hw : HasGaussianLaw id (μ.prod ν) := IsGaussian.hasGaussianLaw_id
  exact hw.map_fun (combine (ι := ι) a b)

theorem Centered.mix_mean (h : Centered μ A) (g : Centered ν B) (a b : ℝ) (i : ι) :
    ∫ p, combine a b p i ∂μ.prod ν = 0 := by
  let := h.law.isProbabilityMeasure
  let := g.law.isProbabilityMeasure
  simp only [combine_apply]
  rw [integral_add (((h.int i).comp_fst ν).const_mul a) (((g.int i).comp_snd μ).const_mul b),
    integral_const_mul,integral_const_mul,integral_fun_fst (fun x : ι → ℝ ↦ x i),
    integral_fun_snd (fun y : ι → ℝ ↦ y i),
    h.mean,g.mean]
  simp

theorem Centered.mix_covariance (h : Centered μ A) (g : Centered ν B) (a b c d : ℝ)
    (i j : ι) :
    cov[fun p ↦ combine a b p i,fun p ↦ combine c d p j; μ.prod ν]
      = a*c*A i j + b*d*B i j := by
  let := h.law.isProbabilityMeasure
  let := g.law.isProbabilityMeasure
  have hx (i : ι) : MemLp (fun p ↦ p.1 i) 2 (μ.prod ν) := (h.lp i).comp_fst ν
  have hy (i : ι) : MemLp (fun p ↦ p.2 i) 2 (μ.prod ν) := (g.lp i).comp_snd μ
  have hxx : cov[fun p ↦ p.1 i,fun p ↦ p.1 j; μ.prod ν] = A i j := by
    have hc := covariance_map_fun (μ := μ.prod ν)
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
      measurable_fst.aemeasurable
    simpa [h.covar] using hc.symm
  have hyy : cov[fun p ↦ p.2 i,fun p ↦ p.2 j; μ.prod ν] = B i j := by
    have hc := covariance_map_fun (μ := μ.prod ν)
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
      measurable_snd.aemeasurable
    simpa [g.covar] using hc.symm
  have hxy := covariance_fst_snd_prod (h.lp i) (g.lp j)
  have hyx : cov[fun p ↦ p.2 i,fun p ↦ p.1 j; μ.prod ν] = 0 := by
    rw [covariance_comm]
    exact covariance_fst_snd_prod (h.lp j) (g.lp i)
  change cov[(fun p ↦ a*p.1 i) + (fun p ↦ b*p.2 i),
    (fun p ↦ c*p.1 j) + (fun p ↦ d*p.2 j); μ.prod ν] = _
  rw [covariance_add_left ((hx i).const_mul a) ((hy i).const_mul b)
    (((hx j).const_mul c).add ((hy j).const_mul d)),
    covariance_add_right ((hx i).const_mul a) ((hx j).const_mul c) ((hy j).const_mul d),
    covariance_add_right ((hy i).const_mul b) ((hx j).const_mul c) ((hy j).const_mul d)]
  simp only [covariance_const_mul_left,covariance_const_mul_right,hxx,hyy,hxy,hyx]
  ring

theorem Centered.mix (h : Centered μ A) (g : Centered ν B) (a b : ℝ) :
    Centered ((μ.prod ν).map (combine a b)) (fun i j ↦ a^2 * A i j + b^2 * B i j) :=
  centered_map (h.mix_law g a b) (h.mix_mean g a b)
    (fun i j ↦ by simpa only [sq] using h.mix_covariance g a b a b i j)

#print axioms Centered.mix
end
end KiwiLean.P4b.Gauss
