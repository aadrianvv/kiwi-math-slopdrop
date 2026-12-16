import KiwiLean.R398.RadialEquation

/-!
# The boundary-value solution and starting value in (10)–(11)

Use z=(1-cos(x/2))/2. This equals sin²(x/4); the first two
derivatives of z put the hypergeometric equation into radial form.
The resulting starting value is the exact transform used in §7.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Metric
open scoped Real Topology
noncomputable section

def coord (x : ℝ) : ℝ := 1/2 - Real.cos (x/2)/2
def speed (x : ℝ) : ℝ := Real.sin (x/2)/4
def accel (x : ℝ) : ℝ := Real.cos (x/2)/8

def along (a : ℕ → ℂ) (x : ℝ) : ℂ := powerSum a (coord x)

def value (s : ℂ) (x : ℝ) : ℂ := along (coeff s 0) x * transform s

def first (s : ℂ) (x : ℝ) : ℂ := speed x * along (diff (coeff s 0)) x * transform s

def second (s : ℂ) (x : ℝ) : ℂ :=
  (accel x * along (diff (coeff s 0)) x +
   (speed x:ℂ)^2 * along (diff (diff (coeff s 0))) x) * transform s

theorem coord_sq (x : ℝ) : coord x = Real.sin (x/4)^2 := by
  rw [coord,Real.sin_sq_eq_half_sub,show 2*(x/4) = x/2 by ring]

theorem coord_deriv (x : ℝ) : HasDerivAt coord (speed x) x := by
  have h := ((((hasDerivAt_id' x).div_const 2).cos).div_const 2).const_sub (1/2)
  exact h.congr_deriv (by unfold speed;ring)

theorem speed_deriv (x : ℝ) : HasDerivAt speed (accel x) x :=
  ((((hasDerivAt_id' x).div_const 2).sin).div_const 4).congr_deriv (by unfold accel;ring)

theorem coord_range (x : ℝ) : coord x ∈ Icc (0:ℝ) 1 := by
  rw [coord]
  exact ⟨by linarith [Real.cos_le_one (x/2)],by linarith [Real.neg_one_le_cos (x/2)]⟩

theorem coord_lt {x : ℝ} (hx : x ∈ Ico (0:ℝ) (2*π)) : ‖(coord x:ℂ)‖ < 1 := by
  obtain ⟨a,b⟩ := hx
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coord_range x).1,coord]
  have lt := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ x/2) le_rfl
    (by linarith : x/2 < π)
  rw [Real.cos_pi] at lt
  linarith

theorem value_continuous (s : ℂ) : Continuous (value s) := by
  have c := Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr
    (fun x => (coord_deriv x).continuousAt))
  have sub (x : ℝ) : (coord x:ℂ) ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (coord_range x).1]
    exact (coord_range x).2
  exact ((powerSum_continuous s 0).comp_continuous c sub).mul continuous_const

theorem along_deriv {a : ℕ → ℂ} (ha : Good a) {x : ℝ} (hx : x ∈ Ico (0:ℝ) (2*π)) :
    HasDerivAt (along a) (speed x * along (diff a) x) x := by
  have h := (ha.derivative (coord_lt hx)).comp_ofReal.scomp x (coord_deriv x)
  rw [Complex.real_smul] at h
  exact h

theorem value_deriv (s : ℂ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) (2*π)) :
    HasDerivAt (value s) (first s x) x :=
  (along_deriv (coeff_good s 0) hx).mul_const _

theorem first_deriv (s : ℂ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) (2*π)) :
    HasDerivAt (first s) (second s x) x := by
  have h := ((speed_deriv x).ofReal_comp.mul
    (along_deriv (coeff_good s 0).next hx)).mul_const (transform s)
  exact h.congr_deriv (by unfold second;ring)

theorem value_zero (s : ℂ) : value s 0 = transform s := by
  simp [value,along,coord,powerSum_zero,coeff]

theorem first_zero (s : ℂ) : first s 0 = 0 := by simp [first,speed]

theorem value_right {s : ℂ} (lo : 0 ≤ s.re) : value s (2*π) = 1 := by
  have z : coord (2*π) = 1 := by
    unfold coord
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cos_pi]
    norm_num
  rw [value,along,z,ofReal_one,powerSum_one s lo,transform,mul_inv_cancel₀ (denom_ne lo)]

theorem speed_sq (x : ℝ) : (speed x:ℂ)^2 = coord x * (1-(coord x:ℂ))/4 := by
  have eq : speed x ^ 2 = coord x * (1-coord x)/4 := by
    unfold speed coord
    nlinarith [Real.sin_sq_add_cos_sq (x/2)]
  exact_mod_cast eq

theorem drift_eq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (2*π)) :
    3*(accel x:ℂ) + (Real.cot (x/2):ℂ)*speed x = 3/4 * (5/6 - 5/3*(coord x:ℂ)) := by
  obtain ⟨a,b⟩ := hx
  have p := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x/2) (by linarith : x/2 < π)
  have eq : 3*accel x + Real.cot (x/2)*speed x = 3/4 * (5/6 - 5/3*coord x) := by
    rw [speed,accel,coord,Real.cot_eq_cos_div_sin]
    field_simp
    ring
  simpa only [ofReal_mul,ofReal_add,ofReal_div,ofReal_sub,ofReal_ofNat] using congrArg Complex.ofReal eq

theorem equation (s : ℂ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (2*π)) :
    3 * second s x + (Real.cot (x/2):ℂ) * first s x = s * value s x := by
  have h := hyper_equation s (coord_lt (Ioo_subset_Ico_self hx))
  unfold second first value along
  rw [speed_sq]
  linear_combination 3/4 * transform s * h +
    (powerSum (diff (coeff s 0)) (coord x) * transform s) * drift_eq hx

end
end KiwiLean.R398.Arm.Transform.Radial
