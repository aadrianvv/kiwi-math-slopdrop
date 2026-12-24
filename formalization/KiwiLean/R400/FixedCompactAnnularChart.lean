import KiwiLean.R400.FixedAnnularCoordinate
import KiwiLean.R400.FixedBoundaryCrossing
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp

/-!
# The compact contour preimages in the actual upper-half-plane annular chart

Use the logarithmic/exponential coordinate from the existing §3
chart at a general outer radius. For every inner radius r in (1,R)
and every angle, the lifted source lies strictly inside the upper
half-plane and projects to r exp(i θ). A single compact angle
interval covers the whole contour and the original unit-interval
winding anchor.
-/

namespace KiwiLean.R400.FixedCompactAnnularChart

open Complex Set Metric
open FixedBoundaryCrossing
noncomputable section

def annularBand (R : ℝ) : Set ℂ := {z | 1<‖z‖ ∧ ‖z‖<R}

def outerChart (R : ℝ) (τ : ℂ) : ℂ :=
  exp ((-I*((Real.log R/Real.pi:ℝ):ℂ))*log τ)

def circleChartPhase (R r θ : ℝ) : ℂ :=
  (I*((Real.pi/Real.log R:ℝ):ℂ))*((Real.log r:ℂ)+(θ:ℂ)*I)

def chartCircle (R r θ : ℝ) : ℂ := exp (circleChartPhase R r θ)

def angleRange : Set ℝ := Icc (-Real.pi) (2*Real.pi)

theorem annularBand_open (R : ℝ) : IsOpen (annularBand R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem outerChart_mem {R : ℝ} {τ : ℂ} (Rone : 1<R) (up : 0<τ.im) :
    outerChart R τ∈annularBand R := by
  let s := Real.log R/Real.pi
  have sPos : 0<s := div_pos (Real.log_pos Rone) Real.pi_pos
  have sPi : s*Real.pi=Real.log R := div_mul_cancel₀ _ Real.pi_ne_zero
  have argp : 0<τ.arg := by
    apply lt_of_le_of_ne (Complex.arg_nonneg_iff.2 up.le)
    intro eq
    exact up.ne' (Complex.arg_eq_zero_iff.1 eq.symm).2
  have hi : τ.arg<Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr up.ne')
  have phase : ((-I*(s:ℂ))*log τ).re=s*τ.arg := by
    simp only [mul_re,mul_im,neg_re,neg_im,I_re,I_im,ofReal_re,ofReal_im,log_im]
    ring
  change 1<‖exp ((-I*(s:ℂ))*log τ)‖ ∧ ‖exp ((-I*(s:ℂ))*log τ)‖<R
  rw [norm_exp,phase]
  refine ⟨?_,?_⟩
  · simpa only [Real.exp_zero] using Real.exp_lt_exp.2 (mul_pos sPos argp)
  · have h := mul_lt_mul_of_pos_left hi sPos
    rw [sPi] at h
    simpa only [Real.exp_log (show 0<R from zero_lt_one.trans Rone)] using Real.exp_lt_exp.2 h

theorem outerChart_analytic {R : ℝ} {τ : ℂ} (up : 0<τ.im) :
    AnalyticAt ℂ (outerChart R) τ :=
  (analyticAt_const.mul (analyticAt_id.clog (Complex.mem_slitPlane_iff.2 (Or.inr up.ne')))).cexp

private theorem phase_arg {R r θ : ℝ} :
    (circleChartPhase R r θ).im=Real.pi*(Real.log r)/Real.log R := by
  simp only [circleChartPhase,mul_im,mul_re,add_im,add_re,I_re,I_im,ofReal_im,ofReal_re]
  ring

private theorem phase_arg_bounds {R r θ : ℝ} (rOne : 1<r) (rR : r<R) :
    0<(circleChartPhase R r θ).im ∧ (circleChartPhase R r θ).im<Real.pi := by
  rw [phase_arg]
  have lR : 0<Real.log R := Real.log_pos (rOne.trans rR)
  refine ⟨div_pos (mul_pos Real.pi_pos (Real.log_pos rOne)) lR,(div_lt_iff₀ lR).2 ?_⟩
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (zero_lt_one.trans rOne) rR) Real.pi_pos

theorem chartCircle_upper {R r θ : ℝ} (rOne : 1<r) (rR : r<R) :
    0<(chartCircle R r θ).im := by
  rw [chartCircle,exp_im]
  obtain ⟨lo,hi⟩ := phase_arg_bounds (θ:=θ) rOne rR
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi lo hi)

theorem outerChart_at_circle {R r θ : ℝ} (rOne : 1<r) (rR : r<R) :
    outerChart R (chartCircle R r θ)=degreeCircle r θ := by
  obtain ⟨lo,hi⟩ := phase_arg_bounds (θ:=θ) rOne rR
  have lR : 0<Real.log R := Real.log_pos (rOne.trans rR)
  have e : (-I*((Real.log R/Real.pi:ℝ):ℂ))*circleChartPhase R r θ=
      (Real.log r:ℂ)+(θ:ℂ)*I := by
    simp only [circleChartPhase,ofReal_div]
    have k : -I*((Real.log R:ℂ)/(Real.pi:ℂ))*(I*((Real.pi:ℂ)/(Real.log R:ℂ)))=1 := by
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero,ofReal_ne_zero.mpr lR.ne']
      ring_nf
      rw [I_sq]
      ring
    rw [← mul_assoc,k,one_mul]
  rw [outerChart,chartCircle,log_exp (by linarith [Real.pi_pos] : -Real.pi<(circleChartPhase R r θ).im)
    hi.le,e,exp_add,← Complex.ofReal_exp,Real.exp_log (zero_lt_one.trans rOne)]
  rfl

theorem chartCircle_continuous (R r : ℝ) : Continuous (chartCircle R r) := by
  unfold chartCircle circleChartPhase
  fun_prop

theorem circle_covered_by_angleRange {r : ℝ} {z : ℂ} (nz : ‖z‖=r) :
    ∃ θ∈angleRange, degreeCircle r θ=z := by
  refine ⟨z.arg,⟨(neg_pi_lt_arg z).le,(arg_le_pi z).trans (by linarith [Real.pi_pos])⟩,?_⟩
  change (r:ℂ)*exp ((z.arg:ℂ)*I)=z
  rw [← nz,norm_mul_exp_arg_mul_I]

end
end KiwiLean.R400.FixedCompactAnnularChart
