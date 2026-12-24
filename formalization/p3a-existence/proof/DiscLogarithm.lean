import ExactBoundedEuler
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
namespace KiwiLean.P3a
open scoped Topology

/-- A zero-free holomorphic quotient on the disk has a logarithm normalized
at zero, with real part exactly the log-modulus used in the radial bound. -/
theorem disc_logarithm (H : ℂ→ℂ) (h0 : H 0=1)
    (hH : ∀ z, ‖z‖<1 → AnalyticAt ℂ H z ∧ H z≠0) :
    ∃ L : ℂ→ℂ, L 0=0 ∧ ∀ z, ‖z‖<1 →
      HasDerivAt L (deriv H z / H z) z ∧
      AnalyticAt ℂ L z ∧ Complex.exp (L z)=H z ∧ (L z).re = Real.log ‖H z‖ := by
  let D := Metric.ball (0:ℂ) 1
  have hd : DifferentiableOn ℂ H D := by
    intro z hz
    exact (hH z (by simpa only [D,Metric.mem_ball,dist_zero_right] using hz)).1.differentiableAt.differentiableWithinAt
  have hnz (z : ℂ) (hz : z∈D) : H z≠0 :=
    (hH z (by simpa only [D,Metric.mem_ball,dist_zero_right] using hz)).2
  have hD : IsOpen D := Metric.isOpen_ball
  have hQ : DifferentiableOn ℂ (fun z => deriv H z / H z) D :=
    (hd.deriv hD).div hd hnz
  obtain ⟨L,hL0,hL⟩ := hQ.isExactOn_ball.with_val_at 0 0
  let Q (z : ℂ) := Complex.exp (L z) / H z
  have hder (z : ℂ) (hz : z∈D) : HasDerivAt Q 0 z := by
    have Hder := ((hH z (by simpa only [D,Metric.mem_ball,dist_zero_right] using hz)).1.differentiableAt).hasDerivAt
    have Hexp := (Complex.hasDerivAt_exp (L z)).comp z (hL z hz)
    have Hdiv := Hexp.div Hder (hnz z hz)
    change HasDerivAt (fun z => Complex.exp (L z) / H z) 0 z
    have hc : (Complex.exp (L z) * (deriv H z / H z) * H z -
        (Complex.exp ∘ L) z * deriv H z) / H z^2 = 0 := by
      rw [Function.comp_apply, mul_assoc, div_mul_cancel₀ _ (hnz z hz),sub_self,zero_div]
    rw [hc] at Hdiv
    exact Hdiv
  have hQ1 : D.EqOn Q (fun _ => 1) := by
    apply hD.eqOn_of_deriv_eq (convex_ball (0:ℂ) 1).isPreconnected
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt) (differentiableOn_const 1)
    · intro z hz
      rw [(hder z hz).deriv,deriv_const]
    · exact Metric.mem_ball_self zero_lt_one
    · simp [Q,hL0,h0]
  have hLD : DifferentiableOn ℂ L D :=
    fun w hw => (hL w hw).differentiableAt.differentiableWithinAt
  refine ⟨L,hL0,?_⟩
  intro z hz
  have hzD : z∈D := by simpa only [D,Metric.mem_ball,dist_zero_right] using hz
  have hh : Complex.exp (L z)=H z := by
    have E : Q z = 1 := hQ1 hzD
    change Complex.exp (L z)/H z=1 at E
    simpa only [one_mul] using (div_eq_iff (hnz z hzD)).mp E
  refine ⟨hL z hzD,hLD.analyticOnNhd hD z hzD,hh,?_⟩
  rw [← hh,Complex.norm_exp,Real.log_exp]

#print axioms disc_logarithm
end KiwiLean.P3a
