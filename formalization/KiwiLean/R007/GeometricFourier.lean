import KiwiLean.R007.BlockFourier
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Integral.Pi
/-! Genuine one-variable geometric Fourier transform and its uniform
damping. The frequency is written as twice the half-phase. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset

def phase (x:ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
@[simp] theorem norm_phase (x:ℝ) : ‖phase x‖=1 := Complex.norm_exp_ofReal_mul_I _
def geomPhi (r t:ℝ) : ℂ := ((1-r:ℝ):ℂ) / (1-(r:ℂ)*phase (2*t))

theorem integral_geom_phase (p:unitInterval) (hp:p≠0) (t:ℝ) :
    (∫ x:ℕ, phase (2*t)^x ∂geometricMeasure p) = geomPhi (1-(p:ℝ)) t := by
  have pp : 0<(p:ℝ) := lt_of_le_of_ne p.property.1 (by
    intro h; apply hp; apply Subtype.ext; exact h.symm)
  let r : ℝ := 1-(p:ℝ)
  have r₀ : 0≤r := sub_nonneg.mpr p.property.2
  have hn : ‖(r:ℂ)*phase (2*t)‖<1 := by
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r₀]
    dsimp [r]; linarith
  rw [integral_geometricMeasure hp]
  calc
    _ = ∑' n:ℕ,(p:ℂ)*((r:ℂ)*phase (2*t))^n := by
      apply tsum_congr; intro n
      simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
      change _ = (p:ℂ)*((r:ℂ)^n * _)
      dsimp [r]; push_cast; ring
    _ = (p:ℂ)*(1-(r:ℂ)*phase (2*t))⁻¹ :=
      ((hasSum_geometric_of_norm_lt_one hn).mul_left (p:ℂ)).tsum_eq
    _ = geomPhi (1-(p:ℝ)) t := by simp [geomPhi,r, div_eq_mul_inv]

private lemma denominator_sq (r t:ℝ) :
    ‖(1:ℂ)-(r:ℂ)*phase (2*t)‖^2 = (1-r)^2 + 4*r*Real.sin t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [phase,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,zero_mul,sub_zero,add_zero,zero_sub]
  have h : r^2*(Real.sin (2*t)^2+Real.cos (2*t)^2)=r^2 := by rw [Real.sin_sq_add_cos_sq,mul_one]
  have h' := congrArg (fun x:ℝ => 2*r*x) (Real.cos_two_mul_eq_one_sub t)
  nlinarith only [h,h']

theorem geomPhi_norm_le (r t:ℝ) (hr:0≤r) (hr':r<1) :
    ‖geomPhi r t‖ ≤ Real.exp (-(r/2)*Real.sin t^2) := by
  let d := ‖(1:ℂ)-(r:ℂ)*phase (2*t)‖
  let v := ‖geomPhi r t‖
  have d0 : 0≤d := norm_nonneg _
  have v0 : 0≤v := norm_nonneg _
  have h := denominator_sq r t
  change d^2=_ at h
  have hlow : 1-r ≤ d := by nlinarith [mul_nonneg hr (sq_nonneg (Real.sin t))]
  have dp : 0<d := by linarith
  have dhi : d ≤ 2 := by
    dsimp [d]
    calc
      _ ≤ ‖(1:ℂ)‖+‖(r:ℂ)*phase (2*t)‖ := norm_sub_le _ _
      _ ≤ _ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]; linarith
  have q : v*d=1-r := by
    change ‖((1-r:ℝ):ℂ) / (1-(r:ℂ)*phase (2*t))‖ * d = _
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr'.le)]
    exact div_mul_cancel₀ _ (ne_of_gt dp)
  have vl : v≤1 := (mul_le_mul_iff_left₀ dp).mp (by
    calc v*d = 1-r := q
         _ ≤ 1*d := by simpa using hlow)
  have q2 := congrArg (fun x:ℝ => x^2) q
  have e : (1-v)*(1+v)*d^2=4*r*Real.sin t^2 := by nlinarith only [h,q2]
  have vpos : 0≤(1-v)*(1+v) := mul_nonneg (sub_nonneg.mpr vl) (by linarith)
  have d2 : d^2≤4 := by nlinarith [mul_nonneg (show 0≤2-d by linarith) (show 0≤2+d by linarith)]
  have l := mul_le_mul_of_nonneg_left d2 vpos
  have l' := mul_le_mul_of_nonneg_left (show 1+v≤2 by linarith) (sub_nonneg.mpr vl)
  change v≤_
  nlinarith only [e,l,l',Real.add_one_le_exp (-(r/2)*Real.sin t^2)]

#print axioms integral_geom_phase
#print axioms geomPhi_norm_le
end KiwiLean.R007.BlockFourier
