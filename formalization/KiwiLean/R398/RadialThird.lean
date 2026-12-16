import KiwiLean.R398.RadialEdges

/-!
# Differentiating the radial equation once more

We expose estimates with the exact cotangent and cosecant coefficients.
The following bounds can then be rescaled on either half of the interval
using only the distance to the closer endpoint.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Metric
open scoped Real Topology
noncomputable section

def slopeCot (x : ℝ) : ℝ := -1/(2*Real.sin (x/2)^2)

def third (s : ℂ) (x : ℝ) : ℂ :=
  (s * first s x - (slopeCot x * first s x + (Real.cot (x/2):ℂ) * second s x)) / 3

theorem cot_deriv {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) :
    HasDerivAt (fun y : ℝ => Real.cot (y/2)) (slopeCot x) x := by
  have p := sine_pos h
  have a := (hasDerivAt_id' x).div_const 2
  simp_rw [Real.cot_eq_cos_div_sin]
  apply (a.cos.div a.sin p.ne').congr_deriv
  unfold slopeCot
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (x/2)]

theorem second_deriv (s : ℂ) {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) :
    HasDerivAt (second s) (third s x) x := by
  have ic := Ioo_subset_Ico_self h
  have d := (((value_deriv s ic).const_mul s).sub
    ((cot_deriv h).ofReal_comp.mul (first_deriv s ic))).div_const 3
  apply HasDerivAt.congr_of_eventuallyEq d
  filter_upwards [isOpen_Ioo.mem_nhds h] with y hy
  change second s y = (s * value s y - (Real.cot (y/2):ℂ)*first s y) / 3
  linear_combination (1/3) * equation s hy

theorem cot_bound {x d : ℝ} (p : 0 < d) (low : d/π ≤ Real.sin (x/2)) :
    |Real.cot (x/2)| * d ≤ π ∧ |slopeCot x| * d^2 ≤ π^2 := by
  have a := (div_pos p Real.pi_pos).trans_le low
  have b := (div_le_iff₀ Real.pi_pos).mp low
  have nn := pow_le_pow_left₀ p.le b 2
  rw [Real.cot_eq_cos_div_sin,abs_div,abs_of_pos a,div_mul_eq_mul_div,slopeCot,
    abs_div,abs_neg,abs_one,abs_of_pos (by positivity : 0 < 2*Real.sin (x/2)^2),
    div_mul_eq_mul_div,one_mul]
  constructor
  · rw [div_le_iff₀ a]
    linarith only [b,mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (x/2)) p.le]
  · rw [div_le_iff₀ (by positivity : 0 < 2*Real.sin (x/2)^2)]
    linarith only [nn,sq_nonneg d]

theorem cot_left {x : ℝ} (a : 0 < x) (b : x ≤ π) :
    |Real.cot (x/2)| * x ≤ π ∧ |slopeCot x| * x^2 ≤ π^2 := by
  apply cot_bound a
  rw [show x / π = 2/π*(x/2) by ring]
  exact Real.mul_le_sin (by linarith) (by linarith)

theorem cot_right {x : ℝ} (a : π ≤ x) (b : x < 2*π) :
    |Real.cot (x/2)| * (2*π-x) ≤ π ∧ |slopeCot x| * (2*π-x)^2 ≤ π^2 := by
  apply cot_bound (sub_pos.mpr b)
  rw [show (2*π-x) / π = 2/π*(π-x/2) by ring]
  simpa only [Real.sin_pi_sub] using
    (Real.mul_le_sin (by linarith : 0 ≤ π-x/2) (by linarith : π-x/2 ≤ π/2))

theorem second_norm {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) :
    ‖second s x‖ ≤ ‖s‖ + |Real.cot (x/2)| * ‖first s x‖ := by
  have eq := eq_sub_of_add_eq (equation s h)
  have b := norm_sub_le (s * value s x) ((Real.cot (x/2):ℂ)*first s x)
  rw [← eq,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs] at b
  linarith only [b,norm_nonneg (second s x),
    mul_le_of_le_one_right (norm_nonneg s) (value_norm lo (Ioo_subset_Icc_self h))]

theorem third_norm (s : ℂ) (x : ℝ) :
    ‖third s x‖ ≤ ‖s‖ * ‖first s x‖ + |slopeCot x| * ‖first s x‖ +
      |Real.cot (x/2)| * ‖second s x‖ := by
  unfold third
  rw [norm_div,Complex.norm_ofNat]
  have h := norm_sub_le (s * first s x)
    ((slopeCot x:ℂ)*first s x + (Real.cot (x/2):ℂ) * second s x)
  have a := h.trans (add_le_add_right (norm_add_le _ _) _)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs] at a
  linarith only [a,norm_nonneg (s * first s x -
    ((slopeCot x:ℂ)*first s x + (Real.cot (x/2):ℂ) * second s x))]

end
end KiwiLean.R398.Arm.Transform.Radial
