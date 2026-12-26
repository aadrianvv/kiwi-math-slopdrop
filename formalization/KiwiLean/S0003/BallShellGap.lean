import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! An all-separations lower increment from the explicit Newtonian
potential of a unit ball. No differentiability or smoothness of the
intersection ridge of two balls is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric
open scoped RealInnerProductSpace
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The equilibrium potential of the unit ball (β=d−2),
extended by one on the whole closed ball. -/
def shellValue (β:ℕ) (R:ℝ):ℝ := ((max 1 R)^β)⁻¹

theorem shellValue_bounds (β:ℕ) (R:ℝ) : 0 ≤ shellValue β R ∧ shellValue β R ≤ 1 := by
  have one:1≤max 1 R:=le_max_left _ _
  have ge:1≤(max 1 R)^β:=one_le_pow₀ one
  exact ⟨inv_nonneg.mpr (zero_le_one.trans ge),inv_le_one_of_one_le₀ ge⟩

/-- On a fixed spherical cap about the displacement direction, even the
β=1 potential has a linear loss up to unit separation and a fixed loss
thereafter. All larger exponents only improve it. -/
theorem sphere_cap_loss (β:ℕ) (bpos:0<β) {θ e:H} (unitθ:‖θ‖=1) (unite:‖e‖=1)
    (close:dist θ e<1) (t:ℝ) (tn:0≤t) :
    shellValue β ‖θ+t • e‖ ≤ 1-min t 1/4 := by
  have sq:‖θ-e‖^2<1:=by
    rw [dist_eq_norm] at close
    nlinarith only [sq_lt_sq' (by linarith [norm_nonneg (θ-e)] : -(1:ℝ)<‖θ-e‖) close]
  rw [norm_sub_sq_real,unitθ,unite] at sq
  have ih : 1/2 ≤ inner ℝ θ e := by linarith
  have dt:=real_inner_le_norm θ (θ+t • e)
  rw [inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right,unitθ] at dt
  let q:=min t 1
  have q0:0≤q:=le_min tn zero_le_one
  have q1:q≤1:=min_le_right _ _
  have qt:q≤t:=min_le_left _ _
  have r : 1+q/2 ≤ max 1 ‖θ+t • e‖ := by
    refine le_trans ?_ (le_max_right _ _)
    linarith only [dt,mul_le_mul_of_nonneg_left ih tn,qt]
  have pos : 0 < (max 1 ‖θ+t • e‖)^β := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) _
  have rp : max 1 ‖θ+t • e‖ ≤ (max 1 ‖θ+t • e‖)^β := by
    simpa only [pow_one] using (pow_le_pow_right₀ (le_max_left 1 ‖θ+t • e‖) bpos)
  change _ ≤ 1-q/4
  unfold shellValue
  apply (inv_le_iff_one_le_mul₀ pos).mpr
  have base : 1 ≤ (1+q/2)*(1-q/4) := by
    nlinarith only [mul_nonneg q0 (sub_nonneg.mpr q1),q0]
  have m : (0:ℝ) ≤ 1-q/4 := by linarith only [q1]
  have z := base.trans (mul_le_mul_of_nonneg_right (r.trans rp) m)
  simpa only [mul_comm] using z

#print axioms sphere_cap_loss
end KiwiLean.S0003
