import KiwiLean.R033.HyperbolicGram

/-! Gaussian Slepian comparison for the *finite polynomial*, not its limiting
white-noise approximation.  An exact two-by-two Lorentz identity applies even
when the two evaluation points have opposite signs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Real

def finiteK (d : ℕ) (s t : ℝ) : ℝ :=
  stationary s t * (1-(arg s*arg t)^d)

def finiteSD (d : ℕ) (t : ℝ) : ℝ := sqrt (1-(arg t^d)^2)

theorem power_arg_lt (t : ℝ) {d : ℕ} (hd : 0<d) : |arg t^d|<1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) (abs_arg t) hd.ne'

private theorem sq_arg_lt (t : ℝ) {d : ℕ} (hd : 0<d) : (arg t^d)^2<1 := by
  have B:=power_arg_lt t hd
  nlinarith [sq_abs (arg t^d), mul_pos (sub_pos.mpr B) (show 0<1+|arg t^d| by positivity)]

theorem finiteSD_sq (t : ℝ) {d : ℕ} (hd : 0<d) :
    (finiteSD d t)^2=1-(arg t^d)^2 :=
  sq_sqrt (sub_pos.mpr (sq_arg_lt t hd)).le

theorem finiteSD_pos (t : ℝ) {d : ℕ} (hd : 0<d) : 0<finiteSD d t :=
  sqrt_pos_of_pos (sub_pos.mpr (sq_arg_lt t hd))

theorem finiteSD_le_one (t : ℝ) {d : ℕ} (hd : 0<d) : finiteSD d t ≤ 1 := by
  nlinarith [finiteSD_sq t hd,sq_nonneg (arg t^d)]

theorem finiteK_diag (t : ℝ) {d : ℕ} (hd : 0<d) :
    finiteK d t t = (finiteSD d t)^2 := by
  rw [finiteSD_sq t hd]
  simp [finiteK,stationary,mul_pow,sq]

theorem finiteK_corr_ge (s t : ℝ) {d : ℕ} (hd : 0<d) :
    finiteSD d s * finiteSD d t * stationary s t ≤ finiteK d s t := by
  rw [finiteK,mul_comm (finiteSD d s * finiteSD d t),mul_pow]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (cosh_pos _)).le
  have ab : arg s^d * arg t^d < 1 := by
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul]
    simpa only [one_mul] using mul_lt_mul_of_nonneg (power_arg_lt s hd) (power_arg_lt t hd)
      (abs_nonneg _) (abs_nonneg _)
  have ss : (finiteSD d s * finiteSD d t)^2 ≤ (1-(arg s)^d*(arg t)^d)^2 := by
    rw [mul_pow,finiteSD_sq _ hd,finiteSD_sq _ hd]
    nlinarith [sq_nonneg ((arg s)^d-(arg t)^d)]
  exact (sq_le_sq₀ (mul_nonneg (finiteSD_pos _ hd).le (finiteSD_pos _ hd).le)
    (sub_pos.mpr ab).le).1 ss

#print axioms finiteK_corr_ge
end KiwiLean.R033
