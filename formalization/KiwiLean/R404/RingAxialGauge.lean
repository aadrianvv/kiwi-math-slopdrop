import KiwiLean.R404.RingChartGauge

/-! # The gauge of the actual equilateral embedding of the axial paint

The solid central square from the lattice model is, in the Euclidean
embedding, a rhombus.  Its values on the two lattice coordinates are
not the real and imaginary parts. -/

noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric

def axialU (z : ℂ) : ℝ := z.re - z.im/Real.sqrt 3
def axialV (z : ℂ) : ℝ := 2*z.im/Real.sqrt 3
def axialValue (z : ℂ) : ℝ := max |axialU z| |axialV z|

private theorem root_bounds : 1 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 := by
  constructor <;> nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]

theorem axial_nonneg (z : ℂ) : 0 ≤ axialValue z :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem axial_smul (t : ℝ) (tp : 0 ≤ t) (z : ℂ) :
    axialValue (t • z) = t*axialValue z := by
  have x : axialU (t • z) = t*axialU z := by
    simp only [axialU,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have y : axialV (t • z) = t*axialV z := by
    simp only [axialV,Complex.smul_im,smul_eq_mul]
    ring
  unfold axialValue
  rw [x,y,abs_mul,abs_mul,abs_of_nonneg tp,mul_max_of_nonneg _ _ tp]

theorem axial_variation (z w : ℂ) : |axialValue z-axialValue w| ≤ 3*dist z w := by
  let d := dist z w
  have dn : 0 ≤ d := dist_nonneg
  have b : |z.im-w.im|/Real.sqrt 3 ≤ d := by
    have old : |z.im-w.im| ≤ d := by simpa only [d,dist_eq_norm,Complex.sub_im] using Complex.abs_im_le_norm (z-w)
    exact (div_le_iff₀ (by positivity)).mpr (old.trans
      ((le_mul_of_one_le_right dn root_bounds.1)))
  have a : |z.re-w.re| ≤ d := by simpa only [d,dist_eq_norm,Complex.sub_re] using Complex.abs_re_le_norm (z-w)
  have x : |axialU z-axialU w| ≤ 2*d := by
    rw [show axialU z-axialU w = (z.re-w.re)-(z.im-w.im)/Real.sqrt 3 by unfold axialU;ring]
    exact (abs_sub _ _).trans (by rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)];linarith)
  have y : |axialV z-axialV w| ≤ 2*d := by
    rw [show axialV z-axialV w = 2*((z.im-w.im)/Real.sqrt 3) by unfold axialV;ring,
      abs_mul,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  exact (abs_max_sub_max_le_max _ _ _ _).trans ((max_le
    ((abs_abs_sub_abs_le _ _).trans x) ((abs_abs_sub_abs_le _ _).trans y)).trans (by linarith))

theorem norm_le_axial (z : ℂ) : ‖z‖ ≤ 3*axialValue z := by
  have s : 0 < Real.sqrt 3 := by positivity
  have left : |axialU z| ≤ axialValue z := le_max_left _ _
  have right : |axialV z| ≤ axialValue z := le_max_right _ _
  have re : z.re = axialU z+axialV z/2 := by unfold axialU axialV;ring
  have im : z.im = Real.sqrt 3 * axialV z / 2 := by unfold axialV;field_simp
  have a : |z.re| ≤ |axialU z|+|axialV z|/2 := by
    rw [re];simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using abs_add_le (axialU z) (axialV z/2)
  have b : |z.im| ≤ |axialV z| := by
    rw [im,abs_div,abs_mul,abs_of_pos s,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_right root_bounds.2 (abs_nonneg (axialV z))]
  linarith only [Complex.norm_le_abs_re_add_abs_im z,a,b,left,right,axial_nonneg z]

def paintGauge : PlanarGauge where
  value := axialValue
  continuous := by unfold axialValue axialU axialV;fun_prop
  nonneg := axial_nonneg
  zero := by norm_num [axialValue,axialU,axialV]
  hom := axial_smul
  K := 3
  pos := by norm_num
  domination := norm_le_axial
  variation := axial_variation

#print axioms paintGauge
end KiwiLean.R404.RingTransfer
