import KiwiLean.R404.DriveBound

/-! An exponential weight pays both for clock consumption
and for the modulus of the compensation factor. The extra two
units allow for the final overshoot of the deterministic horizon. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def reserve (L T x : ℝ) :=
  Real.exp (3*L^2*(T+2-x)) * max (T+2-x) 0

theorem reserve_nn (L T x : ℝ) : 0 ≤ reserve L T x :=
  mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

theorem consume {L T x y a : ℝ} (ap : |a| ≤ L) (before : x < T)
    (lo : 0 ≤ y-x) (hi : y-x ≤ 2) (w : ℝ) :
    ‖factor a w (y-x)‖ * reserve L T y ≤ reserve L T x - (y-x) := by
  have b : 0 ≤ T+2-y := by linarith
  have c : 0 ≤ T+2-x := by linarith
  rw [factor_norm,reserve,reserve,max_eq_left b,max_eq_left c,
    ← mul_assoc,← Real.exp_add]
  have sq := pow_le_pow_left₀ (abs_nonneg _) ap 2
  rw [sq_abs] at sq
  have h : 3*a^2*(y-x)+3*L^2*(T+2-y) ≤ 3*L^2*(T+2-x) := by
    linarith only [mul_le_mul_of_nonneg_right sq lo]
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) b).trans
  have one := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 3*L^2*(T+2-x))
  linarith only [mul_le_mul_of_nonneg_right one lo]

#print axioms consume

end
end KiwiLean.R404.Triangular.Drive
