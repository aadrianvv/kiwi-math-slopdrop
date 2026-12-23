import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The exact cusp kernel in the logarithmic white-noise representation of
uniform graphical partitions. At zero its derivative changes sign: it is
not being treated as an everywhere smooth kernel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real MeasureTheory Set Filter
open scoped Topology

def cusp (x:ℝ) : ℝ := Real.exp (-|x|/2) / Real.sqrt 2
def covariance (x:ℝ) : ℝ := (1+|x|/2)*Real.exp (-|x|/2)

theorem cusp_pos (x:ℝ) : 0<cusp x := by unfold cusp; positivity
@[simp] theorem cusp_neg (x:ℝ) : cusp (-x)=cusp x := by simp [cusp]
@[simp] theorem covariance_neg (x:ℝ) : covariance (-x)=covariance x := by simp [covariance]
theorem cusp_continuous : Continuous cusp := by unfold cusp; fun_prop

theorem cusp_negative_derivative {x:ℝ} (hx:x<0) :
    HasDerivAt cusp (cusp x/2) x := by
  have E : cusp =ᶠ[𝓝 x] fun y:ℝ=>exp (y/2)/sqrt 2 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [cusp,abs_of_neg (show y<0 from hy)]
  have F := ((((hasDerivAt_id x).div_const 2).exp).div_const (sqrt 2)).congr_of_eventuallyEq E
  convert F using 1; simp only [cusp,abs_of_neg hx,neg_neg,id_eq]; ring

theorem cusp_positive_derivative {x:ℝ} (hx:0<x) :
    HasDerivAt cusp (-(cusp x/2)) x := by
  have E : cusp =ᶠ[𝓝 x] fun y:ℝ=>exp (-y/2)/sqrt 2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [cusp,abs_of_pos (show 0<y from hy)]
  have F := (((((hasDerivAt_id x).neg.div_const 2).exp).div_const (sqrt 2))).congr_of_eventuallyEq E
  change HasDerivAt cusp (exp (-x/2)*(-1/2)/sqrt 2) x at F
  convert F using 1; simp only [cusp,abs_of_pos hx]; ring

theorem cusp_ae_derivative : ∀ᵐ x:ℝ, |deriv cusp x|=cusp x/2 := by
  have nz : ∀ᵐ x:ℝ, x≠0 := by rw [ae_iff]; simp
  filter_upwards [nz] with x hx
  have P : 0≤cusp x/2 := div_nonneg (cusp_pos x).le (by norm_num)
  rcases lt_or_gt_of_ne hx with h|h
  · rw [(cusp_negative_derivative h).deriv,abs_of_nonneg P]
  · rw [(cusp_positive_derivative h).deriv,abs_neg,abs_of_nonneg P]

theorem cusp_product (x y:ℝ) :
    cusp x*cusp y = (1/2)*exp ((-|x|-|y|)/2) := by
  unfold cusp
  rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2),← exp_add]
  rw [show -|x|/2+-|y|/2=(-|x|-|y|)/2 by ring]
  ring

/-- All three pieces of the actual finite-lag inner product. -/
theorem cusp_left {t x:ℝ} (ht:0≤t) (hx:x≤0) :
    cusp x*cusp (x-t)=((1/2)*exp (-t/2))*exp x := by
  rw [cusp_product,abs_of_nonpos hx,abs_of_nonpos (by linarith : x-t≤0),mul_assoc,←exp_add]
  congr 2
  ring
theorem cusp_middle {t x:ℝ} (hx:0≤x) (ht:x≤t) :
    cusp x*cusp (x-t)=(1/2)*exp (-t/2) := by
  rw [cusp_product,abs_of_nonneg hx,abs_of_nonpos (by linarith : x-t≤0)]
  congr 2
  ring
theorem cusp_right {t x:ℝ} (ht:0≤t) (hx:t≤x) :
    cusp x*cusp (x-t)=((1/2)*exp (t/2))*exp (-x) := by
  rw [cusp_product,abs_of_nonneg (ht.trans hx),abs_of_nonneg (sub_nonneg.mpr hx),mul_assoc,←exp_add]
  congr 2
  ring

#print axioms cusp_ae_derivative
#print axioms cusp_product
#print axioms cusp_left
#print axioms cusp_right
end KiwiLean.R007.Gaussian
