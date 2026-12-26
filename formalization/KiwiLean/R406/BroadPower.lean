import KiwiLean.R406.BroadMode
import KiwiLean.R406.PeriodicStrip

/-! Reflection across the two interior zero directions gives an
antiperiodic function. A growth exponent below the second mode leaves
only a multiple of the fundamental exponential. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling Metric

namespace Transfer
namespace Mode

variable {a d q : ℝ} {P : ℂ → ℂ} (S : Mode a d P)
include S

lemma norm_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.im| ≤ gap a → ‖P z‖ ≤ M*(1 + exp (d*z.re)) := by
  let c := gap a
  let R := π/2
  have cr : c < R := S.angle.gap_small
  have rp : 0 < R := by unfold R;positivity
  have cp : 0 < c := S.angle.gap_pos
  let D := 4 * exp (d*R)
  have dp : 0 < D := by unfold D;positivity
  have pos : 0 < d := by linarith [S.dp]
  have ss := sub_pos.mpr cr
  refine ⟨2*D*c/(R-c) + 4*(R+c)/(R-c),by positivity,?_⟩
  intro z hz
  let x := z.re
  let T := 1 + exp (d*x)
  have tp : 0 < T := by unfold T;positivity
  let f (w : ℂ) := P (x+w)
  have inc (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : (x:ℂ)+w ∈ strip π := by
    change |((x:ℂ)+w).im| < π
    rw [Complex.add_im,Complex.ofReal_im,zero_add]
    exact (Complex.abs_im_le_norm w).trans_lt ((mem_ball_zero_iff.mp hw).trans
      (by unfold R;linarith [pi_pos]))
  have df : DifferentiableOn ℂ f (ball 0 R) :=
    S.diff.comp (differentiableOn_const _ |>.add differentiableOn_id)
      (fun z hz => inc z hz)
  have B (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : (f w).re ≤ D*T := by
    apply (S.majorant _ (inc w hw)).trans
    have e := (Complex.re_le_norm w).trans (mem_ball_zero_iff.mp hw).le
    rw [Complex.add_re,Complex.ofReal_re,mul_add d,exp_add]
    unfold D T
    linarith [one_le_exp_iff.mpr (by positivity : 0 ≤ d*R),
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left e pos.le))
        (exp_pos (d*x)).le]
  have F : ‖f 0‖ ≤ 4*T := by simpa [f,T] using S.axis_bound x
  let w := ↑z.im * Complex.I
  have M : ‖w‖ ≤ c := by simpa [w,c] using hz
  have H := Complex.borelCaratheodory (mul_pos dp tp) df B rp
    (mem_ball_zero_iff.mpr (M.trans_lt cr))
  have E : f w = P z := by unfold f x w;rw [Complex.re_add_im]
  rw [E] at H
  apply H.trans
  calc
    _ ≤ 2*(D*T)*c/(R-c) + 4*T*(R+c)/(R-c) := by gcongr
    _ = _ := by change _ = _ * T; ring

lemma scaled_inside (qp : 0 < q) (e : q*π = gap a) {z : ℂ} (hz : z ∈ strip (2*π)) :
    (q:ℂ)*z ∈ strip π := by
  change |((q:ℂ)*z).im| < π
  rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos qp]
  linarith [mul_lt_mul_of_pos_left (show |z.im| < 2*π from hz) qp,S.angle.gap_small]

lemma scaled_bound (qp : 0 < q) (e : q*π = gap a) :
    ∃ B : ℝ, ∀ z : ℂ, |z.im| ≤ π →
      ‖Complex.exp (-z/2) * P (q*z)‖ ≤ B * exp (1/2 * |z.re|) := by
  obtain ⟨M,mp,hM⟩ := S.norm_bound
  have dp : 0 < d := by linarith [S.dp]
  have qu : d*q < 1 := (mul_lt_mul_iff_left₀ pi_pos).mp (by
    rw [mul_assoc,e,one_mul]; exact S.dq)
  refine ⟨2*M,fun z hz => ?_⟩
  have m : |((q:ℂ)*z).im| ≤ gap a := by
    rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos qp,←e]
    exact mul_le_mul_of_nonneg_left hz qp.le
  rw [norm_mul,Complex.norm_exp,Complex.div_ofNat_re,Complex.neg_re]
  apply (mul_le_mul_of_nonneg_left (hM _ m) (exp_pos _).le).trans
  rw [Complex.re_ofReal_mul]
  rw [←mul_assoc d q z.re]
  have e₁ : exp (-z.re/2) ≤ exp (1/2 * |z.re|) :=
    exp_le_exp.mpr (by linarith [neg_le_abs z.re])
  have e₂ : exp (-z.re/2 + d*q*z.re) ≤ exp (1/2 * |z.re|) := by
    apply exp_le_exp.mpr
    rcases le_total z.re 0 with l|l
    · nlinarith [neg_le_abs z.re,mul_nonpos_of_nonneg_of_nonpos (mul_pos dp qp).le l]
    · nlinarith [le_abs_self z.re,mul_le_mul_of_nonneg_right qu.le l]
  rw [exp_add] at e₂
  linarith [mul_le_mul_of_nonneg_left (add_le_add e₁ e₂) mp.le]

lemma scaled_period (qp : 0 < q) (e : q*π = gap a)
    (z : ℂ) (hz : z ∈ strip (2*π)) (hz' : z + turn ∈ strip (2*π)) :
    Complex.exp (-(z+turn)/2) * P (q*(z+turn)) = Complex.exp (-z/2) * P (q*z) := by
  let w := slide (gap a) (q*z)
  have e₁ : slide (gap a) w = q*(z+turn) := by
    unfold w slide turn
    rw [←e,Complex.ofReal_mul]
    ring
  have e₂ : slide (-gap a) w = q*z := by simp [w,slide]
  have l := S.scaled_inside qp e hz
  have r := S.scaled_inside qp e hz'
  rw [←e₂] at l
  rw [←e₁] at r
  simp only [strip,mem_ofPred_eq,slide_im,abs_lt,gap] at l r
  have hw : |w.im| < a := abs_lt.mpr ⟨by linarith,by linarith⟩
  have h := S.anti w hw
  rw [twins,e₁,e₂] at h
  rw [show -(z+turn)/2 = -z/2 + -(π*Complex.I) by unfold turn; ring,
    Complex.exp_add,Complex.exp_neg_pi_mul_I,eq_neg_of_add_eq_zero_left h]
  ring

lemma inner
    (z : ℂ) (hz : z ∈ strip (2*gap a)) :
    P z = P 0 * Complex.exp (sectorOrder a * z) := by
  let q := gap a / π
  have e : q*π = gap a := div_mul_cancel₀ _ pi_pos.ne'
  have qp : 0 < q := div_pos S.angle.gap_pos pi_pos
  have wide : π < 2*π := by linarith [pi_pos]
  let F (z : ℂ) := Complex.exp (-z/2) * P (q*z)
  have D : DifferentiableOn ℂ F (strip (2*π)) := by
    apply DifferentiableOn.mul
    · fun_prop
    exact S.diff.comp (differentiableOn_const _ |>.mul differentiableOn_id)
      (fun z hz => S.scaled_inside qp e hz)
  obtain ⟨B,hB⟩ := S.scaled_bound qp e
  have H := periodic_rigid wide le_rfl D (S.scaled_period qp e)
    (show (1:ℝ)/2 < 1 by norm_num) hB
  have Z : z / q ∈ strip (2*π) := by
    change |(z/(q:ℂ)).im| < 2*π
    rw [Complex.div_ofReal_im,abs_div,abs_of_pos qp]
    rw [div_lt_iff₀ qp, mul_assoc,mul_comm π,e]
    exact hz
  have J := H _ Z
  have eq : -(z/(q:ℂ))/2 = -(sectorOrder a * z) := by
    simp only [sectorOrder,q,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have gp := S.angle.gap_pos
    field_simp
  have nq : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr qp.ne'
  unfold F at J
  rw [eq,Complex.exp_neg,mul_div_cancel₀ _ nq,mul_zero,neg_zero,zero_div,
    Complex.exp_zero,one_mul,mul_comm _ (P z),← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)] at J
  exact J


theorem power (z : ℂ) (hz : z ∈ strip π) :
    P z = P 0 * Complex.exp (sectorOrder a * z) := by
  let F := fun w : ℂ => P 0 * Complex.exp (sectorOrder a*w)
  have dF : Differentiable ℂ F := by unfold F;fun_prop
  have zp : (0:ℂ) ∈ strip π := by simp [strip,pi_pos]
  have e : P =ᶠ[𝓝 0] F :=
    ((strip_open (2*gap a)).eventually_mem
      (show (0:ℂ) ∈ strip (2*gap a) by simp [strip,S.angle.gap_pos])).mono S.inner
  exact (S.diff.analyticOnNhd (strip_open π)).eqOn_of_preconnected_of_eventuallyEq
    (dF.differentiableOn.analyticOnNhd (strip_open π)) (strip_convex _).isPreconnected zp e hz

end Mode
end Transfer
end KiwiLean.R406
