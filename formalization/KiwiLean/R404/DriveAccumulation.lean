import KiwiLean.R404.DriveRates

/-! Reverse one-step stability and a discrete Gronwall budget for any
finite partition, including repeated times. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def rate (d u ρ : ℝ) := 26*u/d^2 + 4*(2*u+ρ)/d^2

theorem perturb {x y w z : ℂ} {g d u ρ h : ℝ}
    (dp : 0 < d) (hp : 0 ≤ h) (a : d ≤ 1-‖y‖) (b : d ≤ 1-‖z‖)
    (l : ‖x - (y-(h:ℂ)*velocity g y)‖ ≤ 26*u/d^2*h)
    (r : ‖w - (z-(h:ℂ)*velocity g z)‖ ≤ 4*(2*u+ρ)/d^2*h) :
    ‖x-w‖ ≤ (1 + 4/d^2*h)*‖y-z‖ + rate d u ρ*h := by
  have cmp : ‖velocity g y-velocity g z‖ ≤ 4/d^2 * ‖y-z‖ := by
    simpa only [sub_self,abs_zero,add_zero,div_mul_eq_mul_div] using speed_change g g dp a b
  have hv : ‖(h:ℂ)*(velocity g y-velocity g z)‖ ≤ h*(4/d^2*‖y-z‖) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left cmp hp
  have eq : x-w =
      ((x-(y-(h:ℂ)*velocity g y)) - (w-(z-(h:ℂ)*velocity g z))) +
      ((y-z)-(h:ℂ)*(velocity g y-velocity g z)) := by ring
  rw [eq]
  exact ((norm_add_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add l r))
    ((norm_sub_le ..).trans (add_le_add le_rfl hv)))).trans_eq (by unfold rate;ring)

def budget (L B e t : ℝ) := (e + B*t) * Real.exp (L*t)

theorem spend {L B e t h : ℝ} (lp : 0 ≤ L) (bp : 0 ≤ B)
    (ep : 0 ≤ e) (tp : 0 ≤ t) (hp : 0 ≤ h) :
    (1+L*h)*budget L B e t+B*h ≤ budget L B e (t+h) := by
  have one : 1+L*h ≤ Real.exp (L*h) := by rw [add_comm];exact Real.add_one_le_exp _
  have two : 1 ≤ Real.exp (L*(t+h)) := Real.one_le_exp (by positivity)
  have f := mul_le_mul_of_nonneg_right one (show 0 ≤ budget L B e t by unfold budget;positivity)
  have g := mul_le_mul_of_nonneg_left two (show 0 ≤ B*h by positivity)
  apply (add_le_add f ((mul_one _).symm.trans_le g)).trans_eq
  unfold budget
  rw [mul_add L,Real.exp_add]
  ring

#print axioms perturb

end
end KiwiLean.R404.Triangular.Drive
