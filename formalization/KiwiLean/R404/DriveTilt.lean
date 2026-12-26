import KiwiLean.R404.DriveControl

/-! A positive exponential tilt compensating at rate 32 controls
excursions of the true driver before any independent completion. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem tilt_algebra {x z : ℝ} (h : |x| ≤ 1/2) (p : 0 ≤ z) (q : z ≤ 1/4) :
    Real.exp (x-z) ≤ 1 + x + 2*x^2 - z/2 := by
  have sm : |x-z| ≤ 1 := by rw [abs_le] at *; constructor <;> linarith
  have e := (abs_le.mp (Real.exp_bound sm (by decide : 0 < 2))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  nlinarith only [e,sq_nonneg (x+z),sq_nonneg (x-z),mul_le_mul_of_nonneg_left q p]

theorem tilt_small {a u v w d : ℝ} (ap : 1 ≤ a) (tiny : a*u ≤ 1/16)
    (vp : |v| ≤ 1) (tip : |w| ≤ 2*u) (low : 0 ≤ d) (high : d ≤ 2*u^2) :
    Real.exp (a*v*w - 32*a^2*d) ≤ 1 + a*v*w + 2*a^2*w^2 - 16*a^2*d := by
  have p := zero_le_one.trans ap
  have r : |a*v*w| ≤ a * |w| := by
    rw [abs_mul,abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p vp) (abs_nonneg _)
  have s : |a*v*w| ≤ 1/2 := by
    linarith only [r,tiny,mul_le_mul_of_nonneg_left tip p]
  have pos := (abs_nonneg _).trans tip
  have t := pow_le_pow_left₀ (mul_nonneg p (show 0 ≤ u by linarith)) tiny 2
  have q : 32*a^2*d ≤ 1/4 := by
    linarith only [t,mul_le_mul_of_nonneg_left high (sq_nonneg a)]
  have m := pow_le_pow_left₀ (abs_nonneg _) r 2
  rw [sq_abs,mul_pow a |w|,sq_abs] at m
  exact (tilt_algebra s (by positivity) q).trans (by linarith only [m])

theorem tilt_mean {a v m s e : ℝ} (ap : 1 ≤ a) (vp : |v| ≤ 1)
    (lo : |m| ≤ e) (hi : s ≤ 7*e) :
    1 + a*v*m + 2*a^2*s - 16*a^2*e ≤ 1 := by
  have p := zero_le_one.trans ap
  have ep := (abs_nonneg _).trans lo
  have b : a*v*m ≤ a^2*e := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg p]
    exact mul_le_mul ((mul_le_of_le_one_right p vp).trans (by nlinarith)) lo
      (abs_nonneg _) (sq_nonneg _)
  linarith only [b,mul_le_mul_of_nonneg_left hi (sq_nonneg a),mul_nonneg (sq_nonneg a) ep]

#print axioms tilt_small

end
end KiwiLean.R404.Triangular.Drive
