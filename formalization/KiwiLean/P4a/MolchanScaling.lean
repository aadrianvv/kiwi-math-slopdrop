import KiwiLean.P4a.MolchanLaw

/-! Compact-path self-similarity and stationary increments at arbitrary
real deterministic scales. The law of each whole block is used, not an
independence claim about disjoint blocks. -/
namespace KiwiLean.P4a.Molchan
open MeasureTheory ProbabilityTheory Set Real
open KiwiLean.P4b
open scoped unitInterval
noncomputable section

variable {h a T : ℝ} (F : FBM h)

def segment (a T : ℝ) (ω : F.Ω) : C(I, ℝ) :=
  ⟨fun z ↦ F.B (a+T*z) ω - F.B a ω,
    ((F.paths ω).comp (continuous_const.add
      (continuous_const.mul continuous_subtype_val))).sub continuous_const⟩

lemma segment_meas (a T : ℝ) : Measurable (segment F a T) :=
  ContinuousMap.measurable_iff_eval.2 fun _ ↦ (F.measurable _).sub (F.measurable _)

lemma pinned (hh : 0 < h) : ∀ᵐ ω ∂F.μ, F.B 0 ω = 0 := by
  have hm := (F.gaussian.hasGaussianLaw_eval 0).memLp_two
  have hp := F.second 0 0 le_rfl le_rfl
  simp only [fractionalCov,sub_self,abs_zero,zero_rpow (by positivity : 2*h ≠ 0),
    zero_add,zero_div] at hp
  have he := (integral_eq_zero_iff_of_nonneg (f := fun ω ↦ F.B 0 ω * F.B 0 ω)
    (fun ω ↦ mul_self_nonneg _) (hm.integrable_mul hm)).mp hp
  filter_upwards [he] with ω hw
  exact mul_self_eq_zero.mp hw

private lemma covariance_at {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cov[F.B s,F.B t;F.μ] = fractionalCov h s t := by
  simp only [covariance,F.centered,sub_zero]
  exact F.second _ _ hs ht

lemma increments_cov (hh : 0 < h) (ha : 0 ≤ a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cov[fun ω ↦ F.B (a+s) ω - F.B a ω,fun ω ↦ F.B (a+t) ω - F.B a ω; F.μ] =
      fractionalCov h s t := by
  have hm (x : ℝ) := (F.gaussian.hasGaussianLaw_eval x).memLp_two
  rw [covariance_fun_sub_left (hm _) (hm _) F.gaussian.hasGaussianLaw_fun_sub.memLp_two,
    covariance_fun_sub_right (hm _) (hm _) (hm _),covariance_fun_sub_right (hm _) (hm _) (hm _),
    covariance_at F (add_nonneg ha hs) (add_nonneg ha ht),
    covariance_at F (add_nonneg ha hs) ha,covariance_at F ha (add_nonneg ha ht),
    covariance_at F ha ha]
  simp only [fractionalCov,add_sub_cancel_left,
    sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,abs_of_nonneg hs,abs_of_nonneg ht,
    abs_zero,zero_rpow (by positivity : 2*h ≠ 0)]
  ring

lemma scale_cov (hT : 0 ≤ T) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    fractionalCov h (T*s) (T*t) = T^h * (T^h * fractionalCov h s t) := by
  have he : T^(2*h) = T^h*T^h := by
    rw [mul_comm 2,show h*2 = h*((2:ℕ):ℝ) by simp, Real.rpow_mul_natCast hT,sq]
  rw [fractionalCov,fractionalCov,← mul_sub,abs_mul,abs_of_nonneg hT,
    mul_rpow hT hs,mul_rpow hT ht,mul_rpow hT (abs_nonneg _),he]
  ring

theorem segment_law (hh : 0 < h) (ha : 0 ≤ a) (hT : 0 ≤ T) :
    F.μ.map (segment F a T) = F.μ.map (fun ω ↦ T^h • F.block 1 ω) := by
  refine path_law ((F.gaussian.shift a).comp_right (fun z : I ↦ T*z))
    (((F.gaussian.comp_right (fun z : I ↦ 1*z))).smul (fun _ ↦ T^h))
    (segment_meas F _ _) ((measurable_const (a := T^h)).smul (F.block_measurable 1)) ?_ ?_ ?_
  · intro i
    change ∫ ω, (F.B (a+T*i) ω - F.B a ω) ∂F.μ = 0
    rw [integral_sub (F.gaussian.hasGaussianLaw_eval _).integrable
      (F.gaussian.hasGaussianLaw_eval _).integrable,F.centered,F.centered,sub_zero]
  · intro i
    change ∫ ω, (T^h * F.B (1*i) ω) ∂F.μ = 0
    rw [integral_const_mul,F.centered,mul_zero]
  intro i j
  change cov[fun ω ↦ F.B (a+T*i) ω - F.B a ω,fun ω ↦ F.B (a+T*j) ω - F.B a ω; F.μ] =
    cov[fun ω ↦ T^h * F.B (1*i) ω,fun ω ↦ T^h * F.B (1*j) ω; F.μ]
  rw [increments_cov F hh ha (mul_nonneg hT i.2.1) (mul_nonneg hT j.2.1),
    covariance_const_mul_left,covariance_const_mul_right,one_mul,one_mul,
    covariance_at F i.2.1 j.2.1,scale_cov hT i.2.1 j.2.1]

theorem block_law (hh : 0 < h) (hT : 0 ≤ T) :
    F.μ.map (F.block T) = F.μ.map (fun ω ↦ T^h • F.block 1 ω) := by
  rw [← segment_law F hh le_rfl hT]
  apply Measure.map_congr
  filter_upwards [pinned F hh] with ω hw
  ext i
  change F.B (T*i) ω = F.B (0+T*i) ω - F.B 0 ω
  rw [hw,sub_zero,zero_add]

#print axioms segment_law
#print axioms block_law
end
end KiwiLean.P4a.Molchan
