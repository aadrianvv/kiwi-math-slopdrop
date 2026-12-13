import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! The covariance calculation for integrated fractional Brownian motion. -/
namespace KiwiLean.P4b
open Real Set intervalIntegral
open MeasureTheory (volume)
noncomputable section

def fractionalCov (h x y : ℝ) : ℝ :=
  (x^(2*h) + y^(2*h) - |x-y|^(2*h))/2

/-- Integrated covariance, in time order x ≤ y. -/
def areaCov (h x y : ℝ) : ℝ :=
  (y*x^(2*h+1) + x*y^(2*h+1) -
    (x^(2*h+2) + y^(2*h+2) - (y-x)^(2*h+2))/(2*h+2))/(2*(2*h+1))

namespace FBM
variable {x y p h : ℝ}

private theorem distance_integral (hp : 0 < p) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫ v in (0:ℝ)..y, |x-v|^p) = (x^(p+1) + (y-x)^(p+1))/(p+1) := by
  have hc : Continuous (fun v : ℝ ↦ |x-v|^p) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x y)]
  have he : (∫ v in (0:ℝ)..x, |x-v|^p) = ∫ v in (0:ℝ)..x, (x-v)^p := by
    refine integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hx] at hv
    rw [abs_of_nonneg (sub_nonneg.mpr hv.2)]
  have hf : (∫ v in x..y, |x-v|^p) = ∫ v in x..y, (v-x)^p := by
    refine integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hxy] at hv
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv.1)]
  rw [he,hf,integral_comp_sub_left (fun u : ℝ ↦ u^p),
    integral_comp_sub_right (fun u : ℝ ↦ u^p),sub_self,sub_zero,
    integral_rpow (.inl (by linarith)), integral_rpow (.inl (by linarith)),
    Real.zero_rpow (by positivity),sub_zero,sub_zero,add_div]

private theorem distance_double (hp : 0 < p) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫ u in (0:ℝ)..x, ∫ v in (0:ℝ)..y, |u-v|^p) =
      (x^(p+2) + y^(p+2) - (y-x)^(p+2))/(p+2)/(p+1) := by
  have ha : Continuous (fun u : ℝ ↦ u^(p+1)) := by fun_prop
  have hb : Continuous (fun u : ℝ ↦ (y-u)^(p+1)) := by fun_prop
  have he : (∫ u in (0:ℝ)..x, ∫ v in (0:ℝ)..y, |u-v|^p) =
      ∫ u in (0:ℝ)..x, (u^(p+1)+(y-u)^(p+1))/(p+1) := by
    refine integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hx] at hu
    exact distance_integral hp hu.1 (hu.2.trans hxy)
  rw [he,integral_div,integral_add (ha.intervalIntegrable _ _)
    (hb.intervalIntegrable _ _),integral_comp_sub_left (fun u : ℝ ↦ u^(p+1)),
    sub_zero,integral_rpow (.inl (by linarith)),integral_rpow (.inl (by linarith)),
    show p+1+1 = p+2 by ring,Real.zero_rpow (by positivity)]
  ring

theorem integrated_kernel (hh : 0 < h) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫ u in (0:ℝ)..x, ∫ v in (0:ℝ)..y, fractionalCov h u v) = areaCov h x y := by
  have hp : 0 < 2*h := by positivity
  have ha : Continuous (fun u : ℝ ↦ u^(2*h)) := by fun_prop
  have hb : Continuous (fun u : ℝ ↦ y * u^(2*h) + y^(2*h+1)/(2*h+1)) := by fun_prop
  have hd : IntervalIntegrable (fun u : ℝ ↦ ∫ v in (0:ℝ)..y, |u-v|^(2*h)) volume 0 x := by
    have hc : Continuous (fun u : ℝ ↦ (u^(2*h+1)+(y-u)^(2*h+1))/(2*h+1)) := by fun_prop
    refine (hc.intervalIntegrable _ _).congr ?_
    intro u hu
    rw [uIoc_of_le hx] at hu
    exact (distance_integral hp hu.1.le (hu.2.trans hxy)).symm
  have he (u : ℝ) : (∫ v in (0:ℝ)..y, fractionalCov h u v) =
      ((y*u^(2*h) + y^(2*h+1)/(2*h+1)) - (∫ v in (0:ℝ)..y, |u-v|^(2*h)))/2 := by
    have hc : Continuous (fun v : ℝ ↦ |u-v|^(2*h)) := by fun_prop
    have h₀ : Continuous (fun _ : ℝ ↦ u^(2*h)) := continuous_const
    have hab : Continuous (fun v : ℝ ↦ u^(2*h) + v^(2*h)) := h₀.add ha
    unfold fractionalCov
    rw [integral_div,integral_sub (hab.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),integral_add (h₀.intervalIntegrable _ _)
      (ha.intervalIntegrable _ _),integral_const,smul_eq_mul,sub_zero,
      integral_rpow (.inl (by linarith)), Real.zero_rpow (by positivity),sub_zero]
  simp_rw [he]
  rw [integral_div,integral_sub (hb.intervalIntegrable _ _) hd,
    integral_add ((ha.const_mul y).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), integral_const_mul, integral_const,smul_eq_mul,
    sub_zero,integral_rpow (.inl (by linarith)), Real.zero_rpow (by positivity),sub_zero,
    distance_double hp hx hxy,areaCov,div_mul_eq_div_div]
  ring

#print axioms integrated_kernel
end FBM
end
end KiwiLean.P4b
