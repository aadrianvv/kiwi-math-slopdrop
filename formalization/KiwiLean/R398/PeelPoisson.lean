import KiwiLean.R398.PeelArenaPower
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Poisson

/-!
# Herglotz representation for a continuous analytic logarithm

The Poisson formula identifies the real part. Open mapping fixes the
analytic function up to a constant; the normalization at zero then
fixes the imaginary additive constant as well.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

def poissonLift (H : ℂ → ℂ) (w : ℂ) :=
  circleAverage (fun z => herglotzRieszKernel 0 w z • ((H z).re:ℂ)) 0 1

theorem circle_cont {H : ℂ → ℂ} (h : DiffContOnCl ℂ H (ball 0 1)) :
    ContinuousOn H (sphere 0 1) :=
  h.2.mono (sphere_subset_closedBall.trans_eq (closure_ball _ one_ne_zero).symm)

theorem circle_real {H : ℂ → ℂ} (h : DiffContOnCl ℂ H (ball 0 1)) :
    CircleIntegrable (fun z => (H z).re) 0 1 :=
  ContinuousOn.circleIntegrable zero_le_one (Complex.continuous_re.comp_continuousOn (circle_cont h))

theorem off_circle {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) : w ∉ sphere (0:ℂ) |(1:ℝ)| := by
  rw [abs_one,mem_sphere]
  exact (mem_ball.mp hw).ne

theorem poissonLift_re {H : ℂ → ℂ} (h : DiffContOnCl ℂ H (ball 0 1))
    {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) : (poissonLift H w).re = (H w).re := by
  rw [poissonLift,re_circleAverage_herglotzRieszKernel_smul (circle_real h) (off_circle hw)]
  have ci : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 w) • H) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    have hc := continuousOn_herglotzRieszKernel_sphere (off_circle hw)
    rw [abs_one] at hc
    exact (Complex.continuous_re.comp_continuousOn hc).smul (circle_cont h)
  have eq := Complex.reCLM.circleAverage_comp_comm ci
  rw [h.circleAverage_re_herglotzRieszKernel_smul hw] at eq
  simpa only [Function.comp_def,Pi.smul_apply',Complex.reCLM_apply,Complex.smul_re,
    smul_eq_mul,Pi.mul_def] using eq

theorem poissonLift_zero {H : ℂ → ℂ} (h : DiffContOnCl ℂ H (ball 0 1))
    (zero : (H 0).im = 0) : poissonLift H 0 = H 0 := by
  have rw0 : poissonLift H 0 = ↑(circleAverage (fun z => (H z).re) 0 1) := by
    refine Eq.trans ?_ (Complex.ofRealCLM.circleAverage_comp_comm (circle_real h))
    apply circleAverage_congr_sphere
    intro z hz
    have ne : z ≠ 0 := by
      intro eq
      simp [eq] at hz
    simp [herglotzRieszKernel,ne]
  exact Complex.ext (poissonLift_re h (mem_ball_self zero_lt_one))
    (by rw [rw0,Complex.ofReal_im,zero])

theorem poissonLift_eq {H : ℂ → ℂ} (h : DiffContOnCl ℂ H (ball 0 1))
    (zero : (H 0).im = 0) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) : poissonLift H w = H w := by
  have ci : CircleIntegrable (fun z => ((H z).re:ℂ)) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn (circle_cont h))
  have an : AnalyticOnNhd ℂ (poissonLift H) (ball 0 1) :=
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul ci).mono fun _ hz => off_circle hz
  have diff : AnalyticOnNhd ℂ (poissonLift H - H) (ball 0 1) :=
    an.sub (h.1.analyticOnNhd isOpen_ball)
  have eq (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : ((poissonLift H - H) z).re = 0 := by
    rw [Pi.sub_apply,Complex.sub_re,poissonLift_re h hz,sub_self]
  have z : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  obtain ⟨c,constant⟩ := diff.eq_const_of_re_eq_const eq isOpen_ball
    ((convex_ball _ _).isConnected ⟨0,z⟩)
  have res := (constant w hw).trans (constant 0 z).symm
  rw [Pi.sub_apply,Pi.sub_apply,poissonLift_zero h zero,sub_self] at res
  exact sub_eq_zero.mp res

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
