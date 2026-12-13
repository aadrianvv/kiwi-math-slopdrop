import KiwiLean.P4b.GaussianRotate
import KiwiLean.P4b.SmoothTest

/-! A Gaussian Stein identity by differentiating an independent-copy rotation.
The dominating functions have at most quadratic growth. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsGaussian μ]
    (X : E →L[ℝ] (ι → ℝ)) (Y : StrongDual ℝ E)
    {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {C : ℝ}

private lemma rotated_zero (h : Smooth f g C) (hy : ∫ x, Y x ∂μ = 0) (t : ℝ) :
    (∫ p, (Y p.2 - t * Y p.1) * f (X p.1 + t • X p.2) ∂μ.prod μ) = 0 := by
  have hi := (rotate_independent μ t).comp Y.continuous.measurable
    (h.cont.comp X.continuous).measurable
  have he := hi.integral_mul_eq_mul_integral (by fun_prop)
    (show Continuous _ from (h.cont.comp X.continuous).comp
      (continuous_fst.add (continuous_const.smul continuous_snd))).aestronglyMeasurable
  simp only [Pi.mul_apply,Function.comp_apply,map_add,map_sub,map_smul,smul_eq_mul] at he
  have hyi := IsGaussian.integrable_dual μ Y
  rw [integral_sub (hyi.comp_snd μ) ((hyi.comp_fst μ).const_mul t),integral_const_mul,
    integral_fun_fst Y,integral_fun_snd Y,hy] at he
  simpa only [smul_zero,mul_zero,sub_zero,zero_mul] using he

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsGaussian μ] in
private lemma rotated_deriv (h : Smooth f g C) (p : E × E) (t : ℝ) :
    HasDerivAt (fun s ↦ (Y p.2 - s * Y p.1) * f (X p.1 + s • X p.2))
      (-Y p.1 * f (X p.1 + t • X p.2) +
        (Y p.2 - t * Y p.1) * ∑ i, X p.2 i * g i (X p.1 + t • X p.2)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ Y p.2 - s * Y p.1) (-Y p.1) t := by
    simpa using (((hasDerivAt_id' t).mul_const (Y p.1)).const_sub (Y p.2))
  refine hl.mul (h.diff (fun s ↦ X p.1 + s • X p.2) (X p.2) t ?_)
  intro i
  simpa using (((hasDerivAt_id' t).mul_const (X p.2 i)).const_add (X p.1 i))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsGaussian μ] in
private lemma rotated_bound (h : Smooth f g C) (p : E × E) (t : ℝ) (ht : |t| ≤ 1) :
    ‖-Y p.1 * f (X p.1 + t • X p.2) +
      (Y p.2 - t * Y p.1) * ∑ i, X p.2 i * g i (X p.1 + t • X p.2)‖ ≤
      |Y p.1| * C + ∑ i, (|Y p.2| + |Y p.1|) * |X p.2 i| * C := by
  have hy : |Y p.2 - t * Y p.1| ≤ |Y p.2| + |Y p.1| := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht
  rw [Real.norm_eq_abs,Finset.mul_sum]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left (h.bdd _) (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_assoc,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
    (h.bdd' i _) (abs_nonneg _) (by positivity)

omit [CompleteSpace E] [Fintype ι] [SecondCountableTopology E] in
lemma projected_lp (i : ι) : MemLp (fun x ↦ X x i) 2 μ :=
  IsGaussian.memLp_dual μ ((ContinuousLinearMap.proj i).comp X) _ (by simp)

theorem rotated_average (h : Smooth f g C) (hy : ∫ x, Y x ∂μ = 0) :
    (∫ p, -Y p.1 * f (X p.1) +
      Y p.2 * ∑ i, X p.2 i * g i (X p.1) ∂μ.prod μ) = 0 := by
  let F := fun t : ℝ ↦ fun p : E × E ↦ (Y p.2 - t * Y p.1) * f (X p.1 + t • X p.2)
  let F' := fun t : ℝ ↦ fun p : E × E ↦ -Y p.1 * f (X p.1 + t • X p.2) +
      (Y p.2 - t * Y p.1) * ∑ i, X p.2 i * g i (X p.1 + t • X p.2)
  let D := fun p : E × E ↦ |Y p.1| * C + ∑ i, (|Y p.2| + |Y p.1|) * |X p.2 i| * C
  have hyl : MemLp Y 2 μ := IsGaussian.memLp_dual μ Y _ (by simp)
  have hyi := IsGaussian.integrable_dual μ Y
  have hd : Integrable D (μ.prod μ) := by
    refine ((hyi.comp_fst μ).abs.mul_const C).add (integrable_finsetSum _ (fun i _ ↦ ?_))
    exact (((hyl.comp_snd μ).abs.add (hyl.comp_fst μ).abs).integrable_mul
      ((projected_lp μ X i).comp_snd μ).abs).mul_const C
  have hf (t) : Continuous (F t) := by
    have := h.cont
    unfold F
    fun_prop
  have hf' : Continuous (F' 0) := by
    have := h.cont
    have hg := h.cont'
    unfold F'
    fun_prop
  have hi : Integrable (F 0) (μ.prod μ) := by
    simpa only [F,zero_mul,sub_zero,zero_smul,add_zero,Function.comp_apply] using
      h.mul (X.continuous.measurable.comp measurable_fst) (hyi.comp_snd μ)
  have hz : HasDerivAt (fun t ↦ ∫ p, F t p ∂μ.prod μ) (∫ p, F' 0 p ∂μ.prod μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one)
      (Eventually.of_forall fun t ↦ (hf t).aestronglyMeasurable) hi
      hf'.aestronglyMeasurable
      (Eventually.of_forall fun p t ht ↦ rotated_bound X Y h p t
        (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)) hd
      (Eventually.of_forall fun p t _ ↦ rotated_deriv X Y h p t)).2
  have he : (fun t ↦ ∫ p, F t p ∂μ.prod μ) = fun _ ↦ (0:ℝ) :=
    funext fun t ↦ rotated_zero μ X Y h hy t
  rw [he] at hz
  simpa only [F',zero_mul,sub_zero,zero_smul,add_zero] using
    hz.unique (hasDerivAt_const (0:ℝ) (0:ℝ))

#print axioms rotated_average
end
end KiwiLean.P4b.Gauss
