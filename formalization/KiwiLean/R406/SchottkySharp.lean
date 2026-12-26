import KiwiLean.R406.SchottkyDistortion
import KiwiLean.R406.SchottkyHarnack

/-! A version with sharp multiplicative constant and an additive error depending only on the two radii. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

def loss (r R : ℝ) := Real.exp (price r R) * (3+2*(3*Real.exp (price r R)))

theorem large_bound {f : ℂ → ℂ} {r R : ℝ} (rp : 0 < r) (rr : r < R)
    (df : DifferentiableOn ℂ f (ball 0 R)) (ne : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0 ∧ f z ≠ 1)
    (large : 3 * Real.exp (price r R) < height (f 0)) {z : ℂ} (hz : ‖z‖ < r) :
    |height (f z)| ≤ (r + ‖z‖)/(r - ‖z‖)*|height (f 0)| := by
  have B {x : ℂ} (b : ‖x‖ ≤ r) := stays_large rp rr df ne large b
  have p := Real.log_pos (B hz.le)
  have q := Real.log_pos (B (x:=0) (by rw [norm_zero];exact rp.le))
  have a := harnack rp (df.mono (ball_subset_ball rr.le))
    (fun x hx => B (mem_ball_zero_iff.mp hx).le) hz
  unfold height
  rw [abs_of_pos (div_pos p Real.two_pi_pos),abs_of_pos (div_pos q Real.two_pi_pos),
    ←mul_div_assoc]
  exact div_le_div_of_nonneg_right a Real.two_pi_pos.le

theorem sharp {f : ℂ → ℂ} {r R : ℝ} (rp : 0 < r) (rr : r < R)
    (df : DifferentiableOn ℂ f (ball 0 R)) (ne : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0 ∧ f z ≠ 1)
    {z : ℂ} (hz : ‖z‖ < r) :
    |height (f z)| ≤ max (loss r R) ((r + ‖z‖)/(r - ‖z‖)*|height (f 0)|) := by
  by_cases small : |height (f 0)| ≤ 3 * Real.exp (price r R)
  · refine le_max_of_le_left ((distortion rp rr df ne hz.le).1.trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  apply le_max_of_le_right
  rcases lt_abs.mp (lt_of_not_ge small) with h|h
  · exact large_bound rp rr df ne h hz
  · have inv (w : ℂ) : height ((f w)⁻¹) = -height (f w) := by
      rw [height,height,norm_inv,Real.log_inv,neg_div]
    have d := df.inv (fun x hx => (ne x hx).1)
    have N : ∀ x ∈ ball (0:ℂ) R, (f x)⁻¹ ≠ 0 ∧ (f x)⁻¹ ≠ 1 :=
      fun x hx => ⟨inv_ne_zero (ne x hx).1,by simpa using (ne x hx).2⟩
    have H := large_bound (f := fun x => (f x)⁻¹) rp rr d N
      (by rw [inv];linarith) hz
    simpa only [inv,abs_neg] using H

#print axioms sharp
end Schottky
end KiwiLean.R406
