import KiwiLean.R404.DriveRates

/-! Composition of two reverse Euler approximations. The cross term
from evaluating the earlier step at the displaced point is paid by
the square of the total elapsed time. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def defect (u d t : ℝ) := 10*u/d^2*t + 16/d^3*t^2

theorem defect_bound {u d t : ℝ} (dp : 0 < d) (up : 0 ≤ u) (tp : 0 ≤ t)
    (fine : 2*u ≤ d) (tick : t ≤ 2*u^2) : defect u d t ≤ 26*u/d^2*t := by
  unfold defect
  have cmp : t ≤ u*d := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right cmp tp]

theorem compose_error {x y z : ℂ} {u d a v t e : ℝ}
    (dp : 0 < d) (up : 0 ≤ u) (tp : 0 ≤ t) (ep : 0 ≤ e)
    (band : d ≤ 1-‖z‖) (by' : d ≤ 1-‖y‖) (early : |v| ≤ u)
    (speed : ‖y-z‖ ≤ 8/d*e)
    (prev : ‖x - (y - (t:ℂ)*velocity a y)‖ ≤ defect u d t)
    (next : ‖y - (z - (e:ℂ)*velocity (a+v) z)‖ ≤ 6*u/d^2*e) :
    ‖x - (z - ((t+e:ℝ):ℂ)*velocity a z)‖ ≤ defect u d (t+e) := by
  have lhs : x - (z - ((t+e:ℝ):ℂ)*velocity a z) =
      (x - (y - (t:ℂ)*velocity a y)) + (y - (z - (e:ℂ)*velocity (a+v) z)) +
      (e:ℂ)*(velocity a z - velocity (a+v) z) + (t:ℂ)*(velocity a z - velocity a y) := by
    push_cast
    ring
  have f : ‖velocity a z - velocity (a+v) z‖ ≤ 2*u/d^2 := by
    rw [velocity,velocity,← mul_sub,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (by linarith : ‖z‖ ≤ 1)).trans
    apply (radial_change a (a+v) dp band band).trans
    simp only [sub_self,norm_zero,zero_add,show a-(a+v) = -v by ring,abs_neg]
    gcongr
  have g : ‖velocity a z - velocity a y‖ ≤ 4*(8/d*e)/d^2 := by
    apply (speed_change a a dp band by').trans
    rw [sub_self,abs_zero,add_zero,norm_sub_rev]
    gcongr
  have ex (r : ℝ) (rp : 0 ≤ r) (w : ℂ) (b : ℝ) (h : ‖w‖ ≤ b) :
      ‖(r:ℂ)*w‖ ≤ r*b := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rp]
    exact mul_le_mul_of_nonneg_left h rp
  rw [lhs]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add prev next)) (ex e ep _ _ f)))
      (ex t tp _ _ g)).trans ?_)
  unfold defect
  field_simp
  nlinarith [mul_nonneg (mul_nonneg up ep) dp.le]

#print axioms compose_error

end
end KiwiLean.R404.Triangular.Drive
