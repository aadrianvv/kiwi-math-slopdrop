import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A holomorphic function on the punctured plane which grows more slowly
than a simple pole at both ends is constant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

variable {f : ℂ → ℂ} {M s : ℝ}

lemma vanishing_at_zero (sl : s < 1)
    (bound : ∀ z ≠ 0, ‖f z‖ ≤ M * exp (s * |log ‖z‖|)) :
    ContinuousAt (fun z => z * f z) 0 := by
  rw [continuousAt_iff_punctured_nhds,zero_mul]
  have L : Tendsto (fun z : ℂ => log ‖z‖) (𝓝[≠] 0) atBot :=
    tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have H := (tendsto_exp_atBot.comp (L.const_mul_atBot (sub_pos.mpr sl))).const_mul M
  rw [mul_zero] at H
  apply squeeze_zero_norm' _ H
  filter_upwards [L.eventually (eventually_le_atBot 0),self_mem_nhdsWithin] with z hz nz
  have hp := norm_pos_iff.mpr (show z ≠ 0 from nz)
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (bound z nz) hp.le).trans_eq
  change _ = M * exp ((1-s) * log ‖z‖)
  rw [abs_of_nonpos hz,sub_mul,one_mul,sub_eq_add_neg,exp_add,exp_log hp,mul_neg]
  ring

lemma vanishing_at_infinity (sl : s < 1)
    (bound : ∀ z ≠ 0, ‖f z‖ ≤ M * exp (s * |log ‖z‖|)) :
    Tendsto (fun z => f z / z) (cocompact ℂ) (𝓝 0) := by
  have L : Tendsto (fun z : ℂ => log ‖z‖) (cocompact ℂ) atTop :=
    tendsto_log_atTop.comp tendsto_norm_cocompact_atTop
  have H := (tendsto_exp_atBot.comp (L.const_mul_atTop_of_neg (sub_neg.mpr sl))).const_mul M
  rw [mul_zero] at H
  apply squeeze_zero_norm' _ H
  filter_upwards [L.eventually (eventually_ge_atTop 0),
    tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with z hz hp
  rw [norm_div]
  apply (div_le_div_of_nonneg_right (bound z (norm_pos_iff.mp hp)) hp.le).trans_eq
  change _ = M * exp ((s-1) * log ‖z‖)
  rw [abs_of_nonneg hz,sub_mul,one_mul,exp_sub,exp_log hp,mul_div_assoc]

theorem punctured_rigid (sl : s < 1)
    (diff : ∀ z ≠ 0, DifferentiableAt ℂ f z)
    (bound : ∀ z ≠ 0, ‖f z‖ ≤ M * exp (s * |log ‖z‖|)) :
    ∃ c : ℂ, ∀ z ≠ 0, f z = c := by
  let G (z : ℂ) := z * f z
  have H : DifferentiableOn ℂ G univ := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Filter.univ_mem : univ ∈ 𝓝 (0:ℂ))).mp
    exact ⟨fun z hz => (differentiableAt_id.mul (diff z hz.2)).differentiableWithinAt,
      vanishing_at_zero sl bound⟩
  let Q := dslope G 0
  have D : DifferentiableOn ℂ Q univ :=
    (Complex.differentiableOn_dslope (Filter.univ_mem : univ ∈ 𝓝 (0:ℂ))).mpr H
  have E (z : ℂ) (nz : z ≠ 0) : Q z = f z := by
    rw [show Q = dslope G 0 from rfl,dslope_of_ne _ nz,slope_def_field]
    simp [G,nz]
  have DD : Differentiable ℂ (dslope Q 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (Filter.univ_mem : univ ∈ 𝓝 (0:ℂ))).mpr D)
  have L : Tendsto (dslope Q 0) (cocompact ℂ) (𝓝 0) := by
    have I : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have T := (vanishing_at_infinity sl bound).sub (I.const_mul (Q 0))
    rw [mul_zero,sub_zero] at T
    apply T.congr'
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)]
      with z hz
    have nz := norm_pos_iff.mp hz
    rw [dslope_of_ne _ nz,slope_def_field,E _ nz,sub_zero,sub_div,div_eq_mul_inv (Q 0)]
  refine ⟨Q 0, fun z nz => ?_⟩
  have e := DD.apply_eq_of_tendsto_cocompact z L
  rw [dslope_of_ne _ nz,slope_def_field,E _ nz,sub_zero,div_eq_zero_iff,sub_eq_zero] at e
  exact e.resolve_right nz

end Scaling
end KiwiLean.R406
