import KiwiLean.R405.ConeDensityLocal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace KiwiLean.R405
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section

theorem unit_cone_power_integral {p:ℝ} (hp:-1<p) :
    (∫ t in (0:ℝ)..1, |t|^p)=1/(p+1) := by
  calc
    _ = ∫ t in (0:ℝ)..1, t^p := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [abs_of_pos ht.1]
    _ = _ := by
      rw [integral_rpow]
      · simp [Real.zero_rpow (by linarith : p+1≠0)]
      · exact Or.inl hp

/-- For an actual differentiable curve in a normed read space, an
integrable power bound on speed, even only almost everywhere (e.g. excluding
finitely many cone-point or pole hits), bounds its full displacement. -/
theorem cone_power_displacement {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:ℝ→E} (hc:ContinuousOn f (Icc 0 1)) (hd:DifferentiableOn ℝ f (Ioo 0 1))
    {C p:ℝ} (hp:-1<p)
    (bound:∀ᵐ t ∂volume,t∈Ioo (0:ℝ) 1→‖deriv f t‖≤C * |t|^p) :
    ‖f 1-f 0‖≤C/(p+1) := by
  have I : IntervalIntegrable (fun t:ℝ=>C * |t|^p) volume 0 1 :=
    by simpa only [sub_zero] using (cone_power_integrable (a:=0) (b:=1) (c:=0) hp).const_mul C
  have H := norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one hc hd bound I
  rwa [intervalIntegral.integral_const_mul,unit_cone_power_integral hp,
    show C*(1/(p+1))=C/(p+1) by ring] at H

#print axioms unit_cone_power_integral
#print axioms cone_power_displacement
end
end KiwiLean.R405
