import DiscLogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

theorem normalized_logs_eq (f g : ℂ→ℂ) (h0 : f 0=g 0)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (he : ∀ z, ‖z‖<1 → Complex.exp (f z) = Complex.exp (g z)) :
    ∀ z, ‖z‖<1 → f z=g z := by
  let D := Metric.ball (0:ℂ) 1
  have hD : IsOpen D := Metric.isOpen_ball
  have hde : D.EqOn (deriv f) (deriv g) := by
    intro z hz
    have Hf := (Complex.hasDerivAt_exp (f z)).comp z
      ((hf.differentiableAt (hD.mem_nhds hz)).hasDerivAt)
    have Hg := (Complex.hasDerivAt_exp (g z)).comp z
      ((hg.differentiableAt (hD.mem_nhds hz)).hasDerivAt)
    have H : Complex.exp ∘ f =ᶠ[nhds z] Complex.exp ∘ g := by
      filter_upwards [hD.mem_nhds hz] with w hw
      exact he w (by simpa only [D,Metric.mem_ball,dist_zero_right] using hw)
    have hg' := (Hf.congr_of_eventuallyEq H.symm).unique Hg
    rw [he z (by simpa only [D,Metric.mem_ball,dist_zero_right] using hz)] at hg'
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hg'
  have H := hD.eqOn_of_deriv_eq (convex_ball (0:ℂ) 1).isPreconnected hf hg
    hde (Metric.mem_ball_self zero_lt_one) h0
  intro z hz
  exact H (by simpa only [D,Metric.mem_ball,dist_zero_right] using hz)

theorem one_sub_pow_re_pos {z : ℂ} (hz : ‖z‖<1) {k : ℕ} (hk : 0<k) :
    0 < (1-z^k).re := by
  have h : ‖z^k‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hk.ne'
  rw [Complex.sub_re,Complex.one_re]
  linarith [Complex.re_le_norm (z^k)]

theorem one_sub_pow_ne_zero {z : ℂ} (hz : ‖z‖<1) {k : ℕ} (hk : 0<k) :
    1-z^k≠0 := by
  intro h
  have H := one_sub_pow_re_pos hz hk
  rw [h,Complex.zero_re] at H
  exact (lt_irrefl _) H

theorem log_one_sub_pow_analyticAt {z : ℂ} (hz : ‖z‖<1) {k : ℕ} (hk : 0<k) :
    AnalyticAt ℂ (fun u : ℂ => Complex.log (1-u^k)) z := by
  have H : 1-z^k ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_pow_re_pos hz hk))
  exact ((analyticAt_const.sub (analyticAt_id.pow k)).clog H)

#print axioms normalized_logs_eq
#print axioms log_one_sub_pow_analyticAt
end KiwiLean.P3a
