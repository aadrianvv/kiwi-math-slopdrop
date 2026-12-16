import KiwiLean.P4e.PeakMean

/-! Linear regression on the endpoint B(1). A Borel exceptional event
meeting each translate of the regression direction in at most one point
has probability zero. -/
namespace KiwiLean.P4e
open Set ProbabilityTheory MeasureTheory KiwiLean.P4b Real
open scoped unitInterval
noncomputable section

variable {H : ℝ} (hH : 0 < H) (F : FBM H)

def direction (h : 0 < H) : Trajectory :=
  ⟨fun z ↦ fractionalCov H 1 z, by
    have : 0 ≤ 2*H := (mul_pos (by norm_num : (0:ℝ) < 2) h).le
    unfold fractionalCov
    fun_prop⟩

theorem direction_strict : StrictMono (direction hH) := by
  intro s t hst
  have hp : 0 < 2*H := by positivity
  have h₁ := rpow_lt_rpow s.2.1 (show (s:ℝ) < t from hst) hp
  have h₂ := rpow_lt_rpow (sub_nonneg.mpr t.2.2)
    (sub_lt_sub_left (show (s:ℝ) < t from hst) (1:ℝ)) hp
  change fractionalCov H 1 s < fractionalCov H 1 t
  rw [fractionalCov,fractionalCov,abs_of_nonneg (sub_nonneg.mpr s.2.2),
    abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  linarith

theorem direction_pos {t : I} (ht : 0 < (t:ℝ)) : 0 < direction hH t := by
  have hz : direction hH 0 = 0 := by
    change fractionalCov H 1 0 = 0
    simp [fractionalCov,zero_rpow (show 2*H ≠ 0 by positivity)]
  exact hz.ge.trans_lt (direction_strict hH (show (0:I) < t from ht))

def atOne := ContinuousMap.evalCLM ℝ (1:I) (M := ℝ)

def bridge (h : 0 < H) : Trajectory →L[ℝ] Trajectory :=
  ContinuousLinearMap.id ℝ _ - atOne.smulRight (direction h)

theorem one_second (h : 0 < H) :
    (∫ ω, F.block 1 ω 1 * F.block 1 ω 1 ∂F.μ) = 1 := by
  rw [block_second,cov_same h]
  exact one_rpow _

theorem one_law (h : 0 < H) : F.μ.map (fun ω ↦ F.block 1 ω 1) = gaussianReal 0 1 := by
  have hg : HasGaussianLaw (fun ω ↦ F.block 1 ω 1) F.μ := (F.block_law 1).map_fun atOne
  rw [hg.map_eq_gaussianReal,variance_eq_sub hg.memLp_two]
  simp only [Pi.pow_apply,pow_two,block_center,one_second F h,mul_zero,sub_zero,toNNReal_one]

theorem bridge_independent :
    IndepFun (fun ω ↦ F.block 1 ω 1) (fun ω ↦ bridge hH (F.block 1 ω)) F.μ := by
  refine independent_residual ((F.block_law 1).map_fun (atOne.prod (bridge hH)))
    (block_center F 1) ?_
  intro t
  change (∫ ω, F.block 1 ω 1 *
    (F.block 1 ω t - F.block 1 ω 1 * direction hH t) ∂F.μ) = 0
  simp_rw [mul_sub,← mul_assoc]
  rw [integral_sub (block_pair_int F _ _) ((block_pair_int F _ _).mul_const _),
    integral_mul_const,one_second F hH,block_second,one_mul]
  exact sub_self _

theorem null_scalar_fibers {S : Set Trajectory} (hs : MeasurableSet S)
    (hf : ∀ f : Trajectory, ∀ v w : ℝ, v < w →
      f + v • direction hH ∈ S → f + w • direction hH ∈ S → False) :
    F.μ {ω | F.block 1 ω ∈ S} = 0 := by
  let W := (bridge hH) ∘ (F.block 1)
  let V := fun ω ↦ F.block 1 ω 1
  let T := (fun z : Trajectory × ℝ ↦ z.1 + z.2 • direction hH) ⁻¹' S
  have ht : MeasurableSet T := hs.preimage (by fun_prop)
  have hw : Measurable W := (bridge hH).measurable.comp (F.block_measurable 1)
  have hv : Measurable V := (ContinuousMap.measurable_eval _).comp (F.block_measurable 1)
  have hi : IndepFun W V F.μ := (bridge_independent hH F).symm
  have he : {ω | F.block 1 ω ∈ S} = (fun ω ↦ (W ω,V ω)) ⁻¹' T := by
    ext ω
    change F.block 1 ω ∈ S ↔
      (F.block 1 ω - F.block 1 ω 1 • direction hH) + F.block 1 ω 1 • direction hH ∈ S
    rw [sub_add_cancel]
  have hv' : F.μ.map V = gaussianReal 0 1 := one_law F hH
  rw [he,← Measure.map_apply (hw.prodMk hv) ht,
    hi.map_prod_eq_prod_map_map hw.aemeasurable hv.aemeasurable, hv', Measure.prod_apply ht]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h₁ (f : Trajectory) : (Prod.mk f ⁻¹' T).Subsingleton := by
    intro x hx y hy
    exact le_antisymm (not_lt.mp (fun h ↦ hf f y x h hy hx))
      (not_lt.mp (fun h ↦ hf f x y h hx hy))
  simp only [fun f ↦ (h₁ f).measure_zero (gaussianReal 0 1), lintegral_zero]

#print axioms direction_strict
#print axioms bridge_independent
#print axioms null_scalar_fibers
end
end KiwiLean.P4e
