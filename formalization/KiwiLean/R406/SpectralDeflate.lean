import KiwiLean.R406.SpectralModulus
import KiwiLean.R406.SpectralAngle
import KiwiLean.R406.FactorAtZero

/-! A nonzero defect multiplier would have a zero at the origin of
order at least three, forced by its rotation character. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData
variable {U V : ℂ → ℂ} {m : ℕ}

lemma char_limit (d : Differentiable ℂ V) (n : V 0 ≠ 0)
    (e : ∀ z, U z = z^m * V z) (r : ∀ z, U (rot α*z) = -rot (π/5) * U z) :
    rot α ^ m = -rot (π/5) := by
  apply mul_right_cancel₀ n
  have p : 𝓝[≠] (0:ℂ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have H := ((d.continuous.comp (continuous_id.const_mul (rot α))).tendsto 0).mono_left p
  have K : Tendsto (fun z => V (rot α*z)) (𝓝[≠] (0:ℂ)) (𝓝 (V 0)) := by
    simpa [Function.comp_def] using H
  refine tendsto_nhds_unique_of_eventuallyEq (K.const_mul _) (((d.continuous.tendsto 0).mono_left p).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have L := r z
  rw [e,e,mul_pow] at L
  apply mul_left_cancel₀ (pow_ne_zero m (show z ≠ 0 from hz))
  linear_combination L

lemma three_le_of_char (h : rot α ^ m = -rot (π/5)) : 3 ≤ m := by
  by_contra! p
  have H := congrArg Complex.im h
  have L := sin_pos_of_pos_of_lt_pi (by positivity : 0 < π/5) (by linarith [pi_pos])
  have K := sin_pos_of_pos_of_lt_pi (by linarith [α_pos] : 0 < 2*α) (by linarith [α_lt])
  rw [Complex.neg_im,im_rot] at H
  interval_cases m
  · rw [pow_zero,Complex.one_im] at H
    linarith
  · rw [pow_one,im_rot] at H
    linarith [α_sin]
  · rw [sq,←rot_add,←two_mul,im_rot] at H
    linarith

lemma deflated_order (d : Differentiable ℂ V)
    (e : ∀ z, U z = z^m * V z) (s : Small U) : OrderAtMost V 1 := by
  intro c cp
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    d.continuous.continuousOn
  obtain ⟨A,p,H⟩ := s 1 one_pos
  let M := A+|B|+1
  have mp : 0 < M := by unfold M;positivity
  refine ⟨M,mp,fun z => ?_⟩
  rcases le_total ‖z‖ 1 with q|q
  · apply (hB z (by simpa [Metric.mem_closedBall] using q)).trans
    have nm := mul_nonneg mp.le (rpow_nonneg (norm_nonneg z) c)
    have bm : B ≤ M := by unfold M;linarith [le_abs_self B]
    apply le_trans _ (add_one_le_exp _)
    linarith
  have T := H z
  rw [e,norm_mul,norm_pow,one_mul] at T
  apply ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ q)).trans T).trans
  apply exp_le_exp.mpr
  have R : ‖z‖ ≤ ‖z‖^c := by
    simpa using rpow_le_rpow_of_exponent_le q cp.le
  have ma : A ≤ M := by unfold M;linarith [abs_nonneg B]
  have mm : 1 ≤ M := by unfold M;linarith [abs_nonneg B]
  linarith [le_mul_of_one_le_left (rpow_nonneg (norm_nonneg z) c) mm]

end SpectralData
end KiwiLean.R406
