import KiwiLean.P4b.GaussianMixture
import KiwiLean.P4b.SmoothTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Differentiating a bounded smooth test along the Gaussian interpolation. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] {A B : ι → ι → ℝ} {μ ν : Measure (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {C : ℝ}

abbrev atAngle (t : ℝ) : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) := combine (cos t) (sin t)
abbrev velocity (t : ℝ) : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) := combine (-sin t) (cos t)

omit [Fintype ι] in
lemma atAngle_deriv (p : (ι → ℝ) × (ι → ℝ)) (t : ℝ) (i : ι) :
    HasDerivAt (fun s ↦ atAngle s p i) (velocity t p i) t :=
  ((hasDerivAt_cos t).mul_const (p.1 i)).add ((hasDerivAt_sin t).mul_const (p.2 i))

omit [Fintype ι] in
lemma velocity_bound (p : (ι → ℝ) × (ι → ℝ)) (t : ℝ) (i : ι) :
    |velocity t p i| ≤ |p.1 i| + |p.2 i| := by
  rw [velocity,combine_apply]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

theorem angle_deriv (h : Centered μ A) (k : Centered ν B) (hf : Smooth f g C) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ p, f (atAngle s p) ∂μ.prod ν)
      (∫ p, ∑ i, velocity t p i * g i (atAngle t p) ∂μ.prod ν) t := by
  let := h.law.isProbabilityMeasure
  let := k.law.isProbabilityMeasure
  let F' := fun s : ℝ ↦ fun p : (ι → ℝ) × (ι → ℝ) ↦
    ∑ i, velocity s p i * g i (atAngle s p)
  let D := fun p : (ι → ℝ) × (ι → ℝ) ↦ ∑ i, (|p.1 i| + |p.2 i|) * C
  have hd : Integrable D (μ.prod ν) := integrable_finsetSum _ fun i _ ↦
    (((h.int i).comp_fst ν).abs.add ((k.int i).comp_snd μ).abs).mul_const _
  have hb (p : (ι → ℝ) × (ι → ℝ)) (s : ℝ) : ‖F' s p‖ ≤ D p := by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (velocity_bound p s i) (hf.bdd' i _) (abs_nonneg _) (by positivity)
  have hc : Continuous (F' t) := by
    have := hf.cont'
    unfold F'
    fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s p ↦ f (atAngle s p)) (F' := F') (s := Set.univ) (x₀ := t)
    univ_mem (Eventually.of_forall fun s ↦ (hf.cont.comp
      (atAngle s).continuous).aestronglyMeasurable)
    (hf.int (atAngle t).continuous.measurable) hc.aestronglyMeasurable
    (Eventually.of_forall fun p s _ ↦ hb p s) hd
    (Eventually.of_forall fun p s _ ↦ hf.diff (fun r ↦ atAngle r p) (velocity s p)
      s (atAngle_deriv p s))).2

#print axioms angle_deriv
end
end KiwiLean.P4b.Gauss
