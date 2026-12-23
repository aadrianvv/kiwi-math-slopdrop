import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Global-in-the-chord Taylor control, needed because H¹ closeness does
not force near-minimizing velocities to point forward at every time. -/
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every pair in the chosen ball, including opposite-pointing directions.
No pointwise smallness of b-a is required. -/
theorem ambient_taylor_on_ball (F : E→ℝ) (hF : ContDiff ℝ 2 F) (R : ℝ) :
    ∃ B : ℝ,0≤B ∧ ∀a∈closedBall (0:E) R,∀b∈closedBall (0:E) R,
      |F b-F a-(fderiv ℝ F a) (b-a)| ≤ B*‖b-a‖^2 := by
  have hc : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by decide)
  obtain ⟨K,L⟩ := hc.contDiffOn.exists_lipschitzOnWith (by decide) (convex_closedBall (0:E) R) (isCompact_closedBall _ _)
  refine ⟨K,K.coe_nonneg,?_⟩
  intro a ha b hb
  have ss := (convex_closedBall (0:E) R).segment_subset ha hb
  have bd (x : E) (hx : x∈segment ℝ a b) :
      ‖fderiv ℝ F x-fderiv ℝ F a‖ ≤ (K:ℝ)*‖b-a‖ := by
    have H := L.dist_le_mul x (ss hx) a ha
    rw [dist_eq_norm,dist_eq_norm] at H
    exact H.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) K.coe_nonneg)
  have mv := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ ↦ hF.differentiable (by decide) x) bd (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  simpa only [Real.norm_eq_abs,mul_assoc,pow_two] using mv

/-- Uniform replacement of the actual speed-normalized velocity v/s by v
in the first perturbation coefficient for constant s near 1. -/
theorem normalize_constant_speed_error (F : E→ℝ) (hF : ContDiff ℝ 1 F) :
    ∃ B : ℝ,0≤B ∧ ∀u : E,‖u‖=1 →∀v : E,1/2≤‖v‖ →‖v‖≤2 →
      |‖v‖*(F u-F (‖v‖⁻¹ • v))-(F u-F v)| ≤ B*|‖v‖-1| := by
  let S := closedBall (0:E) 2
  obtain ⟨L,hL⟩ := hF.contDiffOn.exists_lipschitzOnWith (by decide) (convex_closedBall (0:E) 2) (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) 2).exists_bound_of_continuousOn hF.continuous.continuousOn
  refine ⟨2*|M|+L,by positivity,?_⟩
  intro u hu v hv h2
  let s := ‖v‖
  let z := s⁻¹ • v
  have s0 : 0<s := by dsimp [s];linarith
  have z1 : ‖z‖=1 := by dsimp [z,s];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s0),inv_mul_cancel₀ s0.ne']
  have uu : u∈S := by simp [S,mem_closedBall,dist_zero_right,hu]
  have zz : z∈S := by simp [S,mem_closedBall,dist_zero_right,z1]
  have vv : v∈S := by simpa [S,mem_closedBall,dist_zero_right] using h2
  have d0 : ‖v-z‖=|s-1| := by
    have eq : v-z=(s-1) • z := by dsimp [z];rw [sub_smul,one_smul,smul_smul,mul_inv_cancel₀ s0.ne',one_smul]
    rw [eq,norm_smul,Real.norm_eq_abs,z1,mul_one]
  have Lb := hL.dist_le_mul v vv z zz
  rw [Real.dist_eq,dist_eq_norm,d0] at Lb
  have Mf (x) (hx : x∈S) : |F x|≤|M| := (hM x hx).trans (le_abs_self _)
  have U : |F u-F z|≤2*|M| := (abs_sub _ _).trans (by linarith [Mf u uu,Mf z zz])
  change |s*(F u-F z)-(F u-F v)| ≤ _
  rw [show s*(F u-F z)-(F u-F v)=(s-1)*(F u-F z)+(F v-F z) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have P := mul_le_mul_of_nonneg_left U (abs_nonneg (s-1))
  nlinarith only [P,Lb]

#print axioms ambient_taylor_on_ball
#print axioms normalize_constant_speed_error
end
end KiwiLean.S0002.Pullback
