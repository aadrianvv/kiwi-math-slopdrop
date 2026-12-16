import KiwiLean.R398.StripInversion

/-!
# An integrable carrier for the simple pole

Use the bilateral transform of a continuous two-sided exponential,
rather than integrating the non-absolutely-convergent pole term. Its
residue is one, its second pole is outside the strip, and on positive
arguments its inverse transform is precisely the required power.
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Complex MeasureTheory
open scoped Real
noncomputable section

def pulse (x : ℝ) : ℂ := exp (min (2*x) (-armExponent*x) : ℝ)

def carrier (s : ℂ) : ℂ := (2-s)⁻¹ + (s-pole)⁻¹

theorem pulse_left {x : ℝ} (h : x ≤ 0) : pulse x = exp (2*x) := by
  rw [pulse,min_eq_left (by unfold armExponent;linarith : 2*x ≤ -armExponent*x)]
  push_cast
  rfl

theorem pulse_right {x : ℝ} (h : 0 ≤ x) : pulse x = exp (pole*x) := by
  rw [pulse,min_eq_right (by unfold armExponent;linarith : -armExponent*x ≤ 2*x),pole]
  push_cast
  rfl

theorem carrier_formula {s : ℂ} (real : s.re = 1) :
    Integrable (fun x : ℝ => exp (-s*x) * pulse x) ∧ laplace pulse s = carrier s := by
  let f : ℝ → ℂ := fun x => exp (-s*x) * pulse x
  have lp : 0 < (2-s).re := by simp [real]
  have rp : (pole-s).re < 0 := by rw [sub_re,pole_re,real];norm_num
  have left : EqOn f (fun x : ℝ => exp ((2-s)*x)) (Iic 0) := by
    intro x h
    dsimp [f]
    rw [pulse_left h,← Complex.exp_add]
    congr 1
    ring
  have right : EqOn f (fun x : ℝ => exp ((pole-s)*x)) (Ioi 0) := by
    intro x h
    dsimp [f]
    rw [pulse_right (le_of_lt h),← Complex.exp_add]
    congr 1
    ring
  have li := (integrableOn_congr_fun left measurableSet_Iic).mpr
    (integrableOn_exp_mul_complex_Iic lp 0)
  have ri := (integrableOn_congr_fun right measurableSet_Ioi).mpr
    (integrableOn_exp_mul_complex_Ioi rp 0)
  constructor
  · have all := li.union ri
    rw [Iic_union_Ioi,integrableOn_univ] at all
    exact all
  · change (∫ x, f x) = _
    rw [← intervalIntegral.integral_Iic_add_Ioi li ri,setIntegral_congr_fun measurableSet_Iic left,
      setIntegral_congr_fun measurableSet_Ioi right,integral_exp_mul_complex_Iic lp,
      integral_exp_mul_complex_Ioi rp,ofReal_zero,mul_zero,mul_zero,Complex.exp_zero,carrier,
      ← neg_sub s pole,neg_div_neg_eq,one_div,one_div]

theorem two_sub_ne {s : ℂ} (hs : s ∈ strip) : 2-s ≠ 0 := by
  intro eq
  have e := congrArg Complex.re eq
  simp at e
  linarith [hs.2]

theorem carrier_frac {s : ℂ} (hs : s ∈ strip) (ne : s ≠ pole) :
    carrier s = (2-pole) / ((2-s)*(s-pole)) := by
  have a := two_sub_ne hs
  have b := sub_ne_zero.mpr ne
  unfold carrier
  field_simp
  ring

theorem carrier_decay : Decays carrier := by
  refine ⟨‖2-pole‖+1,by positivity,?_⟩
  intro z hz high
  have ne : z ≠ pole := fun h => by rw [h,pole_im,abs_zero] at high;linarith
  have one : |z.im| ≤ ‖2-z‖ := by simpa using abs_im_le_norm (2-z)
  have two : |z.im| ≤ ‖z-pole‖ := by simpa [pole_im] using abs_im_le_norm (z-pole)
  have low : z.im^2 ≤ ‖(2-z)*(z-pole)‖ := by
    rw [norm_mul,← sq_abs,pow_two]
    exact mul_le_mul one two (abs_nonneg _) (norm_nonneg _)
  rw [carrier_frac hz ne,norm_div]
  refine (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ ‖2-pole‖ / ‖(2-z)*(z-pole)‖)).trans ?_
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (mul_ne_zero (two_sub_ne hz) (sub_ne_zero.mpr ne)))]
  linarith

theorem carrier_vertical : Integrable (fun t => carrier (point 1 t)) := by
  have c : Continuous (fun t => carrier (point 1 t)) := by
    have a (t : ℝ) : 2-point 1 t ≠ 0 := two_sub_ne (by simp [strip])
    have b (t : ℝ) : point 1 t - pole ≠ 0 := by
      intro e
      have u := congrArg Complex.re e
      rw [sub_re,point_re,pole_re,zero_re] at u
      norm_num at u
    unfold carrier
    exact ((continuous_const.sub (point_cont 1)).inv₀ a).add
      (((point_cont 1).sub continuous_const).inv₀ b)
  obtain ⟨C,cp,h⟩ := carrier_decay
  apply integrable_quadratic cp c
  intro t high
  simpa only [point_im] using h (point 1 t) (by simp [strip]) (by rwa [point_im])

theorem back_carrier {x : ℝ} (xp : 0 ≤ x) :
    back carrier x = (2*π:ℂ) * exp (pole*x) := by
  have ti : Integrable (tilt pulse) := by
    have i := (carrier_formula (s := 1) (by simp)).1
    unfold tilt
    simpa using i
  rw [invert (q := pulse) (by unfold pulse;fun_prop) ti
    (fun t => (carrier_formula (point_re 1 t)).2) carrier_vertical,pulse_right xp]

end
end KiwiLean.R398.Arm.Transform
