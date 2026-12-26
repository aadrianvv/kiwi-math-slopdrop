import KiwiLean.R405.RoundPeriodicDomains
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Exact logarithmic chart on the upper-half-plane scaling quotient
Positive dilations become horizontal translations on the full strip of
height π, so the resulting surface coordinate is onto the whole round
annulus. This is stronger than conjugacy on a smaller invariant collar. -/
namespace KiwiLean.R405
open Set Filter Function Metric Topology Complex Real
noncomputable section

private theorem log_into_strip {z:ℂ} (h:0<z.im) : log z∈stripSource π := by
  constructor
  · rw [Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le)
      (fun he => h.ne' (Complex.arg_eq_zero_iff.mp he.symm).2)
  · rw [Complex.log_im];exact Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')

private theorem exp_into_half {z:ℂ} (h:z∈stripSource π) : Complex.exp z∈upperSource := by
  change 0<(Complex.exp z).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)

private theorem half_nonzero {z:ℂ} (h:0<z.im) : z≠0 := by
  rintro rfl; simp at h

/-- Entire upper half-plane and entire open strip, not a local chart. -/
def logHalfHomeo : upperSource ≃ₜ stripSource π where
  toFun z:=⟨Complex.log z.1,log_into_strip z.2⟩
  invFun z:=⟨Complex.exp z.1,exp_into_half z.2⟩
  left_inv z:=Subtype.ext (Complex.exp_log (half_nonzero z.2))
  right_inv z:=Subtype.ext (Complex.log_exp (by linarith [z.2.1,Real.pi_pos]) z.2.2.le)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    apply (analyticAt_clog (show z.1∈Complex.slitPlane from Or.inr z.2.ne')).continuousAt.comp
      continuous_subtype_val.continuousAt
  continuous_invFun := (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _

theorem logarithm_reads_dilation (z:upperSource) (a:ℝ) (ha:0<a) :
    Complex.log ((a:ℂ)*z.1)=(Real.log a:ℂ)+(logHalfHomeo z:ℂ) :=
  Complex.log_ofReal_mul ha (half_nonzero z.2)

/-- Fibers of the annular coordinate are *exactly* the prescribed geometric
powers, even for negative powers and without selecting any log branch on the
target annulus. -/
theorem annular_level_fibers {T:ℝ} (hT:0<T) (z w:upperSource) :
    Periodic.qParam T (logHalfHomeo z)=Periodic.qParam T (logHalfHomeo w) ↔
      ∃k:ℤ,z.1=(Real.exp (k*T):ℂ)*w.1 := by
  rw [qPeriod_fibers hT.ne']
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have H:=congrArg Complex.exp hk
    change Complex.exp (Complex.log z.1)=Complex.exp (Complex.log w.1+k*(T:ℂ)) at H
    rw [Complex.exp_log (half_nonzero z.2),Complex.exp_add,Complex.exp_log (half_nonzero w.2)] at H
    rw [H,mul_comm,Complex.ofReal_exp]
    norm_cast
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    change Complex.log z.1=Complex.log w.1+k*(T:ℂ)
    rw [hk,Complex.log_ofReal_mul (Real.exp_pos _) (half_nonzero w.2),Real.log_exp,add_comm]
    push_cast
    rfl

#print axioms logHalfHomeo
#print axioms annular_level_fibers
end
end KiwiLean.R405
