import KiwiLean.R412.SchemeWindows
import KiwiLean.R412.LabelScore

/-!
# R412: the scale for segment travel

The factor 4 comes from the full finite-tree reconstruction, not
just the corresponding interval calculation. Keep the same U and
L for both cases and retain the factor two for passing from actual
diameters to half-open bands.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  (H : R.LocalTests)

include H

theorem LocalTests.edge_cost {k : ℝ} (hk : k ≤ R.b) :
    4*k*(R.amp*(2*R.T₀)+R.lip) ≤ R.U := by
  have hb : (1:ℝ) ≤ R.b := by
    exact_mod_cast (show 1 ≤ R.b by have := H.allowance; unfold StarPlan.allowance at this; omega)
  have ht := H.T_large.1
  have hb' : (R.b:ℝ) ≤ (R.b:ℝ)^2 := by nlinarith
  have hh : 0 ≤ R.lip := by unfold lip; positivity
  have ha : 2*R.lip ≤ R.amp*R.T₀ := by
    have hu : R.amp = 1000*(R.b:ℝ)^2 * R.lip := rfl
    rw [hu]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : 2 ≤ 1000*(R.b:ℝ)^2) hh).trans
      (le_mul_of_one_le_right (by positivity) ht)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk.trans hb') (by norm_num))
    (show 0 ≤ R.amp*(2*R.T₀)+R.lip by linarith)).trans
  unfold Scheme.U
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (R.b:ℝ))]

omit H [Fintype L] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] in
theorem label_cost {k r : ℝ} (hk : k ≤ R.b) (hr : 0 ≤ r) :
    4*k*((2*R.amp*R.T₀*R.loss+R.lip)*r) ≤ R.L/2*r := by
  have hp : 0 ≤ (2*R.amp*R.T₀*R.loss+R.lip)*r := by
    unfold amp amplification T₀ loss lip
    positivity
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hp).trans_eq
  unfold Scheme.L loss
  ring

end KiwiLean.R412.Routing.Scheme
