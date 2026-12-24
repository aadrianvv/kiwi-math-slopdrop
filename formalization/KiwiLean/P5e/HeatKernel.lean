import KiwiLean.P5e.HeatPrice
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact Gaussian averaging of the unnormalised planar heat kernel,
proved by one-dimensional completion of squares in each coordinate. -/
namespace KiwiLean.P5e
open Real MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

abbrev Plane := ℝ × ℝ
def radial (x : Plane) := x.1^2+x.2^2
def normal (h : ℝ) := gaussianReal 0 h.toNNReal
def planar (h : ℝ) := (normal h).prod (normal h)

instance (h : ℝ) : IsProbabilityMeasure (normal h) := by unfold normal; infer_instance
instance (h : ℝ) : IsProbabilityMeasure (planar h) := by unfold planar; infer_instance

theorem radial_nonneg (x : Plane) : 0 ≤ radial x := add_nonneg (sq_nonneg _) (sq_nonneg _)

def spike (t x : ℝ) := exp (-x^2/(2*t))
def variance (t h : ℝ) := h*t/(t+h)
def ratio (t h : ℝ) := √(2*π*variance t h) / √(2*π*h)

variable {h t : ℝ}

theorem ratio_sq (hh : 0 < h) (ht : 0 < t) : ratio t h ^ 2 = t/(t+h) := by
  have hv : 0 < variance t h := by unfold variance; positivity
  rw [ratio,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),variance]
  have hp := pi_pos
  field_simp

theorem square_identity (hh : 0 < h) (ht : 0 < t) (x y : ℝ) :
    gaussianPDFReal 0 h.toNNReal y * spike t (x+y) =
      ratio t h * spike (t+h) x *
        gaussianPDFReal (-h*x/(t+h)) (variance t h).toNNReal y := by
  have hv : 0 < variance t h := by unfold variance; positivity
  have he : -y^2/(2*h) + -(x+y)^2/(2*t) =
      -x^2/(2*(t+h)) + -(y - -h*x/(t+h))^2/(2*variance t h) := by
    unfold variance
    field_simp
    ring
  have hc : ratio t h * (√(2*π*variance t h))⁻¹ = (√(2*π*h))⁻¹ := by
    unfold ratio
    field_simp
  unfold gaussianPDFReal spike
  rw [Real.coe_toNNReal _ hh.le,Real.coe_toNNReal _ hv.le,sub_zero,
    mul_assoc,← exp_add,he,exp_add]
  rw [← hc]
  ring

theorem spike_average (hh : 0 < h) (ht : 0 < t) (x : ℝ) :
    (∫ y, spike t (x+y) ∂normal h) = ratio t h * spike (t+h) x := by
  have hv : 0 < variance t h := by unfold variance; positivity
  rw [normal,integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr hh).ne']
  simp_rw [smul_eq_mul,square_identity hh ht]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _
    (Real.toNNReal_pos.mpr hv).ne',mul_one]

theorem split_heat (t : ℝ) (x : Plane) :
    heat t (radial x) = spike t x.1 * spike t x.2 / t := by
  unfold heat radial spike
  rw [← exp_add,neg_add,add_div]

theorem heat_average (hh : 0 < h) (ht : 0 < t) (x : Plane) :
    (∫ y, heat t (radial (x+y)) ∂planar h) = heat (t+h) (radial x) := by
  simp_rw [split_heat,Prod.fst_add,Prod.snd_add]
  rw [planar,integral_div,
    integral_prod_mul (fun u ↦ spike t (x.1+u)) (fun v ↦ spike t (x.2+v)),
    spike_average hh ht,spike_average hh ht]
  rw [mul_mul_mul_comm,← sq,ratio_sq hh ht]
  field_simp

#print axioms heat_average
end
end KiwiLean.P5e