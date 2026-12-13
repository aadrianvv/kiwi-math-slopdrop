import KiwiLean.P4b.Stein
import KiwiLean.P4b.GaussianAngle
import KiwiLean.P4b.ProductGate

/-! The covariance signs imply that the smooth interpolation is nondecreasing. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
noncomputable section

variable {ι : Type*} [Fintype ι] {A B : ι → ι → ℝ} {μ ν : Measure (ι → ℝ)}

theorem angle_covar (h : Centered μ A) (k : Centered ν B) (t : ℝ) (i j : ι) :
    cov[fun p ↦ velocity t p i,fun p ↦ atAngle t p j;μ.prod ν]
      = sin t * cos t * (B i j - A i j) := by
  rw [velocity,atAngle,h.mix_covariance k]
  ring

theorem smooth_nonneg (h : Centered μ A) (k : Centered ν B)
    (hd : ∀ i, A i i = B i i) (hcomp : ∀ i j, A i j ≤ B i j)
    {g : ι → (ι → ℝ) → ℝ} {w : ι → ι → (ι → ℝ) → ℝ} {C : ℝ}
    (hg : ∀ i, Smooth (g i) (w i) C)
    (hsign : ∀ {i j}, i ≠ j → ∀ x, 0 ≤ w i j x) {t : ℝ} (ht : t ∈ Set.Icc 0 (π/2)) :
    0 ≤ ∫ p, ∑ i, velocity t p i * g i (atAngle t p) ∂μ.prod ν := by
  let := h.gaussian
  let := k.gaussian
  let Y : ι → StrongDual ℝ ((ι → ℝ) × (ι → ℝ)) := fun i ↦
    (ContinuousLinearMap.proj i).comp (velocity t)
  have hy (i : ι) : ∫ p, Y i p ∂μ.prod ν = 0 := h.mix_mean k _ _ i
  have hi (i : ι) : Integrable (fun p ↦ velocity t p i * g i (atAngle t p)) (μ.prod ν) :=
    (hg i).mul (atAngle t).continuous.measurable
      (IsGaussian.integrable_dual (μ.prod ν) (Y i))
  have hs : 0 ≤ sin t := sin_nonneg_of_mem_Icc ⟨ht.1,by linarith [ht.2,pi_pos]⟩
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,pi_pos],ht.2⟩
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have he := stein (μ.prod ν) (atAngle t) (Y i) (hg i) (hy i)
  change 0 ≤ ∫ p, Y i p * g i (atAngle t p) ∂μ.prod ν
  rw [he]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  change 0 ≤ cov[fun p ↦ velocity t p i,fun p ↦ atAngle t p j;μ.prod ν] * _
  rw [angle_covar h k]
  by_cases hij : i = j
  · subst j
    rw [hd,sub_self,mul_zero,zero_mul]
  exact mul_nonneg (mul_nonneg (mul_nonneg hs hc) (sub_nonneg.mpr (hcomp i j)))
    (integral_nonneg (fun _ ↦ hsign hij _))

theorem compare_smooth (h : Centered μ A) (k : Centered ν B)
    (hd : ∀ i, A i i = B i i) (hcomp : ∀ i j, A i j ≤ B i j)
    {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {w : ι → ι → (ι → ℝ) → ℝ} {D C : ℝ}
    (hf : Smooth f g D) (hg : ∀ i, Smooth (g i) (w i) C)
    (hsign : ∀ {i j}, i ≠ j → ∀ x, 0 ≤ w i j x) :
    (∫ x, f x ∂μ) ≤ ∫ y, f y ∂ν := by
  let := h.law.isProbabilityMeasure
  let := k.law.isProbabilityMeasure
  let F := fun t : ℝ ↦ ∫ p, f (atAngle t p) ∂μ.prod ν
  have hD (t : ℝ) : HasDerivAt F
      (∫ p, ∑ i, velocity t p i * g i (atAngle t p) ∂μ.prod ν) t :=
    angle_deriv h k hf t
  have hm : MonotoneOn F (Set.Icc 0 (π/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun t _ ↦ (hD t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hD t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hD t).deriv]
    exact smooth_nonneg h k hd hcomp hg hsign (interior_subset ht)
  have h0 (p : (ι → ℝ) × (ι → ℝ)) : atAngle 0 p = p.1 := by
    ext i
    simp [atAngle,combine_apply]
  have h1 (p : (ι → ℝ) × (ι → ℝ)) : atAngle (π/2) p = p.2 := by
    ext i
    simp [atAngle,combine_apply]
  have hl : 0 ≤ π / 2 := by positivity
  have hs := hm (Set.left_mem_Icc.mpr hl) (Set.right_mem_Icc.mpr hl) hl
  simp only [F,h0,h1] at hs
  rwa [integral_fun_fst f,integral_fun_snd f,
    probReal_univ,probReal_univ,one_smul,one_smul] at hs

theorem angle_nonneg (h : Centered μ A) (k : Centered ν B)
    (hd : ∀ i, A i i = B i i) (hcomp : ∀ i j, A i j ≤ B i j)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 (π/2)) :
    0 ≤ ∫ p, ∑ i, velocity t p i * first n i (atAngle t p) ∂μ.prod ν := by
  classical
  exact smooth_nonneg h k hd hcomp (first_smooth n) (fun h ↦ second_nonneg n h) ht

theorem angle_ordered (h : Centered μ A) (k : Centered ν B)
    (hd : ∀ i, A i i = B i i) (hcomp : ∀ i j, A i j ≤ B i j) (n : ℕ) :
    (∫ x, entire n x ∂μ) ≤ ∫ y, entire n y ∂ν := by
  classical
  exact compare_smooth h k hd hcomp (entire_smooth n) (first_smooth n)
    (fun h ↦ second_nonneg n h)

#print axioms angle_nonneg
#print axioms angle_ordered
end
end KiwiLean.P4b.Gauss
