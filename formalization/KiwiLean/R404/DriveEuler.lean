import KiwiLean.R404.DriveGenerator
import KiwiLean.R398.PeelZoom

/-! A uniform Euler estimate for the actual conformal transition at a
single site. The clock-weighted error can be summed across an adaptive
sequence of steps of arbitrarily different sizes. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

def velocity (t : ℝ) (z : ℂ) := z * radial t z

theorem exp_linear {x : ℂ} (sm : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1+x)‖ ≤ ‖x‖^2 := by
  have b := Complex.exp_bound sm (by decide : 0 < 2)
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  linarith only [b,sq_nonneg ‖x‖]

variable {u δ : ℝ} (T : Transition u δ) {z : ℂ} {d : ℝ}

theorem tilt_error (dp : 0 < d) (band : d ≤ 1-‖z‖) (us : u ≤ 1)
    (fine : 2*u ≤ d) (up : 0 ≤ u) :
    ‖T.g z - (1 - (δ:ℂ)*radial 0 z)‖ ≤ 6*u/d^2*δ := by
  have ne := Complex.slitPlane_ne_zero (T.slit z (by rw [mem_closedBall,dist_zero_right];linarith))
  have eq : Complex.exp (-T.logarithm.H z) = T.g z := by
    change Complex.exp (- -Complex.log (T.g z)) = _
    rw [neg_neg,Complex.exp_log ne]
  have low := duration T
  have small : δ ≤ u := T.clock.trans (by nlinarith)
  have size := size_log T dp band
  have first : ‖-T.logarithm.H z‖ ≤ 1 := by
    rw [norm_neg]
    apply size.trans
    rw [div_mul_eq_mul_div,div_le_iff₀ dp]
    linarith
  have a := exp_linear first
  rw [eq,norm_neg] at a
  have quad : ‖T.logarithm.H z‖^2 ≤ 4*u/d^2*δ := by
    refine (pow_le_pow_left₀ (norm_nonneg _) size 2).trans ?_
    field_simp
    nlinarith
  apply (norm_sub_le_norm_sub_add_norm_sub _ (1 + -T.logarithm.H z) _).trans
  rw [show 1 + -T.logarithm.H z - (1 - (δ:ℂ)*radial 0 z) =
      -(T.logarithm.H z - (δ:ℂ)*radial 0 z) by ring,norm_neg]
  exact (add_le_add (a.trans quad) (log_error T dp band)).trans_eq (by ring)

theorem euler (dp : 0 < d) (band : d ≤ 1-‖z‖) (us : u ≤ 1)
    (fine : 2*u ≤ d) (up : 0 ≤ u) :
    ‖T.F z - (z - (δ:ℂ)*velocity 0 z)‖ ≤ 6*u/d^2*δ := by
  unfold Transition.F velocity
  rw [show z - (δ:ℂ)*(z*radial 0 z) = z*(1-(δ:ℂ)*radial 0 z) by ring,
    ← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
    (tilt_error T dp band us fine up)

theorem zoom_euler {V W : Set Site} {p : Site} {D : Pointed V} {E : Pointed W}
    (Z : Zoom D E p u δ) (dp : 0 < d) (band : d ≤ 1-‖z‖) (us : u ≤ 1)
    (fine : 2*u ≤ d) (up : 0 ≤ u) :
    ‖D.change E z - (z - (δ:ℂ)*velocity 0 z)‖ ≤ 6*u/d^2*δ := by
  rw [← Z.value]
  exact euler Z.transition dp band us fine up

#print axioms zoom_euler

end
end KiwiLean.R404.Triangular.Drive
