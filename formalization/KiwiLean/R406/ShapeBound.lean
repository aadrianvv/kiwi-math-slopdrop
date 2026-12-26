import KiwiLean.R406.StripShape

/-! Uniform analytic growth on every strictly smaller strip, from the
real-part majorant and reality and nonnegativity on the central line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Scaling
namespace Shape

variable {P : ℂ → ℂ} (S : Shape P)
include S

lemma axis_real (x : ℝ) : P x = ((P x).re:ℂ) := by
  have H := congrArg Complex.im (S.symm x)
  rw [Complex.conj_ofReal,Complex.conj_im] at H
  exact Complex.ext rfl (by rw [Complex.ofReal_im];linarith)

lemma axis_norm (x : ℝ) : ‖P x‖ = (P x).re := by
  conv_lhs => rw [S.axis_real]
  rw [Complex.norm_real,norm_eq_abs,abs_of_nonneg (S.axis x)]

lemma norm_bound {c : ℝ} (cp : 0 < c) (cl : c < π) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.im| ≤ c → ‖P z‖ ≤ M * (1+exp z.re) := by
  obtain ⟨K,kp,hK⟩ := S.upper
  obtain ⟨R,cr,rl⟩ := exists_between cl
  have rp := cp.trans cr
  let D := (2*exp R + 1)*K
  have dp : 0 < D := by unfold D;positivity
  have ss := sub_pos.mpr cr
  refine ⟨2*D*c/(R-c) + D*(R+c)/(R-c),by positivity,?_⟩
  intro z hz
  let x := z.re
  let T := 1 + exp x
  have tp : 0 < T := by unfold T;positivity
  let f (w : ℂ) := P (x+w)
  have inc (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : (x:ℂ)+w ∈ strip π := by
    change |((x:ℂ)+w).im| < π
    rw [Complex.add_im,Complex.ofReal_im,zero_add]
    exact (Complex.abs_im_le_norm w).trans_lt ((mem_ball_zero_iff.mp hw).trans rl)
  have df : DifferentiableOn ℂ f (ball 0 R) :=
    S.diff.comp (differentiableOn_const _ |>.add differentiableOn_id)
      (fun z hz => inc z hz)
  have B (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : (f w).re ≤ D*T := by
    apply (hK _ (inc w hw)).trans
    have e := (Complex.re_le_norm w).trans (mem_ball_zero_iff.mp hw).le
    rw [Complex.add_re,Complex.ofReal_re,exp_add]
    unfold D T
    rw [mul_right_comm _ K]
    apply mul_le_mul_of_nonneg_right _ kp.le
    nlinarith [exp_pos R,exp_pos x,
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) (exp_pos x).le]
  have F : ‖f 0‖ ≤ D*T := by
    have H := B _ (mem_ball_self rp)
    simpa [f,S.axis_norm] using H
  let w := ↑z.im * Complex.I
  have M : ‖w‖ ≤ c := by simpa [w] using hz
  have H := Complex.borelCaratheodory (mul_pos dp tp) df B rp
    (mem_ball_zero_iff.mpr (M.trans_lt cr))
  have E : f w = P z := by unfold f x w;rw [Complex.re_add_im]
  rw [E] at H
  apply H.trans
  calc
    _ ≤ 2*(D*T)*c/(R-c) + D*T*(R+c)/(R-c) := by gcongr
    _ = _ := by change _ = _ * T; ring

end Shape
end Scaling
end KiwiLean.R406
