import KiwiLean.R406.Drive
import KiwiLean.R406.JoinShape

/-! The exact folded identity forces a common normalization on both
radial products. The central line at a positive angle from their zeros
controls the full negative axis by product comparison. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

structure Coupled (a : ℝ) (n : ℕ) (g C A : ℂ → ℂ) : Prop where
  angle : OpenGap a
  main : Radial g
  factor : Radial C
  drive : Drive A n
  equation : ∀ z, C (rot a*z) * C (rot (-a)*z) = A (g z)^2

lemma Radial.compatible {g : ℂ → ℂ} (R : Radial g) : Compatible (level g) g :=
  ⟨1,one_pos,(R.level_big.eventually (eventually_gt_atTop 0)).mono (fun _ _ => by rw [one_mul])⟩

lemma Radial.normalized {g : ℂ → ℂ} (R : Radial g) :
    Tendsto (fun r : ℝ => log ‖g (-(r:ℂ))‖ / level g r) atTop (𝓝 1) := by
  have H : Tendsto (fun r => 1 + log ‖g (-1)‖ / level g r) atTop (𝓝 (1+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop R.level_big)
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0,
    R.level_big.eventually (eventually_gt_atTop 0)] with r rp lp
  rw [←div_self lp.ne',←add_div,←sub_eq_iff_eq_add.mp (R.level_eq rp).symm]

namespace Coupled
variable {a : ℝ} {n : ℕ} {g C A : ℂ → ℂ} (J : Coupled a n g C A)
include J

lemma mass (r : ℝ) : ‖C (ray a r)‖ = ‖A (g (-(r:ℂ)))‖ := by
  have H := congrArg norm (J.equation (-(r:ℂ)))
  have E := J.factor.symmetric (ray a r)
  rw [ray,map_mul,map_neg,Complex.conj_ofReal,←rot_neg] at E
  rw [norm_mul,norm_pow,mul_comm (rot a),mul_comm (rot (-a)),E,←sq] at H
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H

lemma ray_ne {r : ℝ} (rp : 0 < r) : C (ray a r) ≠ 0 := by
  have H : slide a 0 ∈ strip π := by
    change |(slide a 0).im| < π
    rw [slide_im,Complex.zero_im,zero_add,abs_of_pos J.angle.pos]
    linarith [J.angle.hi,pi_pos]
  simpa only [value,slide,zero_add,ray,rot] using J.factor.nonzero rp H

lemma compatible : Compatible (level g) C := by
  have p := J.angle
  have cp := cos_pos_of_mem_Ioo (x := a) ⟨by linarith [p.pos,pi_pos],p.hi⟩
  have growth := J.drive.high J.main.level_big
    ((eventually_gt_atTop 0).mono (fun _ h => J.main.negative h)) J.main.normalized one_pos
  rw [mul_one] at growth
  have base : Tendsto (fun r => log ‖C (-1)‖ / level g r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop J.main.level_big
  have H := growth.sub base
  rw [sub_zero] at H
  refine ⟨(2*(cos a)⁻¹ + 1)*(n+1),by positivity,?_⟩
  filter_upwards [J.factor.level_projection cp,
    H.eventually (gt_mem_nhds (show (n:ℝ) < n+1 by linarith)),
    eventually_gt_atTop 0,J.main.level_big.eventually (eventually_gt_atTop 0)]
    with r pr h rp lp
  apply pr.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [norm_div,log_div (norm_ne_zero_iff.mpr (J.ray_ne rp))
    (norm_ne_zero_iff.mpr J.factor.base),J.mass,←div_le_iff₀ lp,sub_div]
  exact le_of_lt h

end Coupled
end Scaling
end KiwiLean.R406
