import KiwiLean.R406.OrderNear

/-! A logarithmic peak persists on a small disk when there are no zeros.
Depending on its direction we apply this either to the function or to
its complement. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Transfer

lemma carry {f : ℂ → ℂ} {R K L : ℝ} (rp : 0 < R) (kp : 0 < K) (lp : 0 < L)
    (diff : DifferentiableOn ℂ f (ball 0 R))
    (nz : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0)
    (bound : ∀ z ∈ ball (0:ℂ) R, log ‖f z‖ ≤ K * L)
    (big : L / 2 ≤ log ‖f 0‖) {w : ℂ} (hw : ‖w‖ < R/(8*K+1)) :
    L / 4 ≤ log ‖f w‖ := by
  obtain ⟨P,h0,dP,e⟩ := disk_log rp diff nz
  have E (z : ℂ) (hz : z ∈ ball (0:ℂ) R) :
      log ‖f z‖ = log ‖f 0‖ + (P z).re := by
    rw [e z hz,norm_mul,Complex.norm_exp,log_mul
      (norm_pos_iff.mpr (nz _ (mem_ball_self rp))).ne' (exp_pos _).ne',log_exp]
  have B : MapsTo P (ball 0 R) {v : ℂ | v.re ≤ K * L} := by
    intro z hz
    change (P z).re ≤ _
    linarith [bound z hz,E z hz]
  have H := (lt_div_iff₀ (by positivity : 0 < 8*K+1)).mp hw
  have wr : ‖w‖ < R := by nlinarith [norm_nonneg w]
  have T := Complex.borelCaratheodory_zero (mul_pos kp lp) dP B rp
    (mem_ball_zero_iff.mpr wr) h0
  have Q : ‖P w‖ ≤ L/4 := by
    apply T.trans
    rw [div_le_iff₀ (sub_pos.mpr wr)]
    linarith [mul_lt_mul_of_pos_left H lp]
  rw [E w (mem_ball_zero_iff.mpr wr)]
  linarith [neg_le_abs (P w).re,Complex.abs_re_le_norm (P w)]

lemma central_high {g f : ℂ → ℂ} {z : ℂ}
    (comp : ‖g z‖ ≤ 1 + ‖f z‖) (high : 2*log 3 < mass g z) :
    mass g z / 2 ≤ log ‖f z‖ := by
  have p := log_pos (show (1:ℝ) < 3 by norm_num)
  have h : 1 < ‖f z‖ := by
    by_contra! h
    have H := log_le_log (show 0 < 1+‖g z‖ by positivity)
      (show 1+‖g z‖ ≤ 3 by linarith)
    unfold mass at high
    linarith
  have H : mass g z ≤ log 3 + log ‖f z‖ := by
    rw [mass,←log_mul (by norm_num : (3:ℝ) ≠ 0) (zero_lt_one.trans h).ne']
    exact log_le_log (by positivity) (by linarith)
  linarith

namespace Blowup
variable {g : ℂ → ℂ} {a : ℝ} (S : Blowup g a)
include S

lemma local_chart {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ (f : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ Differentiable ℂ f ∧
      (∀ w, ‖g w‖ ≤ 1 + ‖f w‖) ∧ (∀ w, ‖f w‖ ≤ 1 + ‖g w‖) ∧
      ∀ w ∈ ball z δ, ∀ r : ℝ, 0 < r → f (r*w) ≠ 0 := by
  rcases lt_or_ge z.re 1 with h|h
  · have H := isOpen_lt Complex.continuous_re continuous_norm
    obtain ⟨δ,dp,D⟩ := Metric.mem_nhds_iff.mp
      (H.mem_nhds (show z ∈ {w : ℂ | w.re < ‖w‖} from h.trans_eq hz.symm))
    refine ⟨g,δ,dp,S.entire,fun _ => le_add_of_nonneg_left zero_le_one,
      fun _ => le_add_of_nonneg_left zero_le_one,fun w hw r rp e => ?_⟩
    obtain ⟨x,xp,hx⟩ := S.axis _ e
    have K := mul_lt_mul_of_pos_left (show w.re < ‖w‖ from D hw) rp
    have E : ‖(r:ℂ)*w‖ = ((r:ℂ)*w).re := by
      rw [hx,Complex.norm_real,norm_eq_abs,abs_of_nonneg xp,Complex.ofReal_re]
    rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos rp,Complex.re_ofReal_mul] at E
    exact K.ne E.symm
  have H := isOpen_lt (continuous_norm.div_const (2:ℝ)) Complex.continuous_re
  obtain ⟨δ,dp,D⟩ := Metric.mem_nhds_iff.mp
    (H.mem_nhds (show z ∈ {w : ℂ | ‖w‖/2 < w.re} from by change ‖z‖/2 < z.re; linarith))
  refine ⟨fun x => 1-g x,δ,dp,differentiable_const _ |>.sub S.entire,
    fun w => ?_,fun w => ?_,fun w hw r rp e => ?_⟩
  · have U := norm_sub_le (1:ℂ) (1-g w)
    simpa using U
  · simpa only [norm_one] using norm_sub_le (1:ℂ) (g w)
  have E := (S.geometry (sub_eq_zero.mp e).symm).2
  rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos rp,Complex.re_ofReal_mul] at E
  linarith [mul_lt_mul_of_pos_left (show ‖w‖/2 < w.re from D hw) rp]

end Blowup
end Transfer
end KiwiLean.R406
