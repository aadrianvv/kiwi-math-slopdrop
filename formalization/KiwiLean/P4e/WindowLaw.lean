import KiwiLean.P4e.ResidualMap
import KiwiLean.P4b.FBMProcess

/-! Exact self-similarity, stationary increments and the independent
Banach-space residual at the left endpoint of the final window. -/
namespace KiwiLean.P4e
open Set ProbabilityTheory MeasureTheory KiwiLean.P4b
open scoped unitInterval
noncomputable section

variable {H : ℝ} (F : FBM H)

theorem block_center (s : I) : (∫ ω, F.block 1 ω s ∂F.μ) = 0 := F.centered _

theorem block_second (s t : I) :
    (∫ ω, F.block 1 ω s * F.block 1 ω t ∂F.μ) = fractionalCov H s t := by
  simpa only [FBM.block, ContinuousMap.coe_mk, one_mul] using F.second s t s.2.1 t.2.1

theorem block_pair_int (s t : I) :
    Integrable (fun ω ↦ F.block 1 ω s * F.block 1 ω t) F.μ :=
  ((F.block_law 1).map_fun (ContinuousMap.evalCLM ℝ s)).memLp_two.integrable_mul
    ((F.block_law 1).map_fun (ContinuousMap.evalCLM ℝ t)).memLp_two

theorem cov_same (hH : 0 < H) (t : ℝ) : fractionalCov H t t = t^(2*H) := by
  rw [fractionalCov,sub_self,abs_zero, Real.zero_rpow (by positivity)]
  ring

namespace Window
variable (w : Window)

theorem cov_start : fractionalCov w.H w.initial w.initial = w.sigma^2 := by
  rw [cov_same w.pos,w.sq_power w.initial.2.1]; rfl

theorem cov_reg (t : I) :
    w.sigma⁻¹ * w.scale⁻¹ *
      (fractionalCov w.H w.initial (w.glide t) - fractionalCov w.H w.initial w.initial)
        = w.reg t := by
  have he : |(w.initial:ℝ)-(w.glide t:ℝ)| = w.x*t := by
    rw [abs_of_nonpos (sub_nonpos.mpr (show (w.initial:ℝ) ≤ (w.glide t:ℝ) from w.initial_le t))]
    change -((1-w.x) - (1-w.x + w.x*t)) = _
    ring
  rw [cov_start, fractionalCov, he,w.sq_power w.initial.2.1]
  change w.sigma⁻¹ * w.scale⁻¹ *
    ((w.sigma^2 + (w.glide t:ℝ)^(2*w.H) - (w.x*t)^(2*w.H))/2 - w.sigma^2) =
      ((w.glide t:ℝ)^(2*w.H) - w.sigma^2 - (w.x*t)^(2*w.H))/(2*w.sigma*w.scale)
  have := w.sigma_pos
  have := w.scale_pos
  field_simp
  ring

theorem cov_slide (s t : I) :
    w.scale⁻¹ * w.scale⁻¹ *
      ((fractionalCov w.H (w.glide s) (w.glide t) - fractionalCov w.H (w.glide s) w.initial) -
       (fractionalCov w.H w.initial (w.glide t) - fractionalCov w.H w.initial w.initial))
      = fractionalCov w.H s t := by
  have he : |(w.glide s:ℝ)-(w.glide t:ℝ)| = w.x*|(s:ℝ)-t| := by
    rw [show (w.glide s:ℝ)-(w.glide t:ℝ) = w.x*((s:ℝ)-t) from by
          change (1-w.x+w.x*s)-(1-w.x+w.x*t) = _
          ring, abs_mul,abs_of_pos w.xpos]
  have hi (z : I) : |(w.glide z:ℝ)-(w.initial:ℝ)| = w.x*z := by
    rw [abs_of_nonneg (sub_nonneg.mpr (show (w.initial:ℝ) ≤ (w.glide z:ℝ) from w.initial_le z))]
    change (1-w.x + w.x*z) - (1-w.x) = _
    ring
  rw [cov_same w.pos]
  unfold fractionalCov
  rw [he,hi,abs_sub_comm (w.initial:ℝ),hi,Real.mul_rpow w.xpos.le (abs_nonneg _),
    Real.mul_rpow w.xpos.le s.2.1, Real.mul_rpow w.xpos.le t.2.1,
    w.sq_power w.xpos.le]
  have := w.scale_pos
  unfold scale at *
  field_simp
  ring

variable (B : FBM w.H)

theorem step_law :
    B.μ.map (fun ω ↦ w.step (B.block 1 ω)) = B.μ.map (B.block 1) := by
  apply gaussian_paths_eq ((B.block_law 1).map_fun w.step) (B.block_law 1)
  · intro t
    have hi (z : I) : Integrable (fun ω ↦ B.block 1 ω z) B.μ :=
      ((B.block_law 1).map_fun (ContinuousMap.evalCLM ℝ z)).integrable
    simp_rw [step_apply]
    rw [integral_const_mul,integral_sub (hi _) (hi _)]
    simp [block_center]
  · intro s t
    have hi := block_pair_int B
    simp_rw [step_apply, mul_mul_mul_comm w.scale⁻¹ _ w.scale⁻¹, sub_mul, mul_sub (B.block 1 _ _)]
    have hs (z : I) : Integrable (fun ω ↦
        B.block 1 ω z * B.block 1 ω (w.glide t) - B.block 1 ω z * B.block 1 ω w.initial) B.μ :=
      (hi _ _).sub (hi _ _)
    rw [integral_const_mul,integral_sub (hs _) (hs _),
      integral_sub (hi _ _) (hi _ _),integral_sub (hi _ _) (hi _ _)]
    simp only [block_second, cov_slide]

theorem anchor_center : (∫ ω, w.anchor (B.block 1 ω) ∂B.μ) = 0 := by
  simp [anchor_apply,integral_const_mul,block_center]

theorem anchor_second :
    (∫ ω, w.anchor (B.block 1 ω) * w.anchor (B.block 1 ω) ∂B.μ) = 1 := by
  simp_rw [anchor_apply, mul_mul_mul_comm w.sigma⁻¹ _ w.sigma⁻¹]
  rw [integral_const_mul,block_second,cov_start]
  have := w.sigma_pos
  field_simp

theorem anchor_law : B.μ.map (fun ω ↦ w.anchor (B.block 1 ω)) = gaussianReal 0 1 := by
  have h := (B.block_law 1).map_fun w.anchor
  rw [h.map_eq_gaussianReal, variance_eq_sub h.memLp_two]
  simp only [Pi.pow_apply,pow_two, anchor_center, anchor_second, mul_zero, sub_zero, Real.toNNReal_one]

theorem reg_moment (t : I) :
    (∫ ω, w.anchor (B.block 1 ω) * w.step (B.block 1 ω) t ∂B.μ) = w.reg t := by
  simp_rw [anchor_apply,step_apply,mul_mul_mul_comm w.sigma⁻¹ _ w.scale⁻¹,
    mul_sub (B.block 1 _ w.initial)]
  rw [integral_const_mul,integral_sub (block_pair_int B _ _) (block_pair_int B _ _),
    block_second,block_second,cov_reg]

theorem residual_independent :
    IndepFun (fun ω ↦ w.anchor (B.block 1 ω)) (fun ω ↦ w.residual (B.block 1 ω)) B.μ := by
  apply independent_residual ((B.block_law 1).map_fun (w.anchor.prod w.residual)) (w.anchor_center B)
  intro t
  have ha := ((B.block_law 1).map_fun w.anchor).memLp_two
  have hs := (((B.block_law 1).map_fun w.step).map_fun (ContinuousMap.evalCLM ℝ t)).memLp_two
  have hh (f : Trajectory) : w.anchor f * w.residual f t =
      (w.denom t)⁻¹ * (w.anchor f * w.step f t - w.anchor f * w.anchor f * w.reg t) := by
    rw [residual_apply]
    ring
  change (∫ ω, w.anchor (B.block 1 ω) * w.residual (B.block 1 ω) t ∂B.μ) = 0
  simp_rw [hh]
  have hx : Integrable (fun ω ↦ w.anchor (B.block 1 ω) * w.step (B.block 1 ω) t) B.μ :=
    ha.integrable_mul hs
  have hy : Integrable (fun ω ↦ w.anchor (B.block 1 ω) * w.anchor (B.block 1 ω)) B.μ :=
    ha.integrable_mul ha
  rw [integral_const_mul,integral_sub hx (hy.mul_const _),integral_mul_const,reg_moment,anchor_second]
  ring

#print axioms step_law
#print axioms anchor_law
#print axioms residual_independent
end Window
end
end KiwiLean.P4e
