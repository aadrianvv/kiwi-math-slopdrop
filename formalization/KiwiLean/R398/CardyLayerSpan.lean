import KiwiLean.R398.CardyBoxGeometric

/-!
# A uniform power law from geometric annulus spacing

The same elementary estimate will be used for ordinary lattice
boxes and for chart half-rings. The exponent is allowed to be
different in the two applications.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real
open scoped Topology
noncomputable section

def layerExponent (A p : ℝ) := -log p / log A

variable {A p a b : ℝ}

theorem layerExponent_pos (base : 1 < A) (pos : 0 < p) (gap : p < 1) : 0 < layerExponent A p :=
  div_pos (neg_pos.mpr (log_neg pos gap)) (log_pos base)

theorem layerExponent_eq (base : 1 < A) (pos : 0 < p) : A^(-layerExponent A p) = p := by
  have ap := zero_lt_one.trans base
  rw [rpow_def_of_pos ap]
  have lp := log_pos base
  rw [show log A * -layerExponent A p = log p by unfold layerExponent;field_simp]
  exact exp_log pos

theorem layer_span (base : 1 < A) (pos : 0 < p) (gap : p < 1) (ap : 0 < a) (ab : a ≤ b) :
    ∃ n : ℕ, A^n*a ≤ b ∧ p^n ≤ A^(layerExponent A p) * (a/b)^(layerExponent A p) := by
  obtain ⟨n,l,r⟩ := exists_nat_pow_near ((one_le_div ap).mpr ab) base
  refine ⟨n,(le_div_iff₀ ap).mp l,?_⟩
  have bp := ap.trans_le ab
  have xp := zero_lt_one.trans base
  rw [div_lt_iff₀ ap,pow_succ] at r
  let ξ := layerExponent A p
  have hξ := layerExponent_pos base pos gap
  have small : (A^n)⁻¹ ≤ A*(a/b) := by
    rw [inv_le_iff_one_le_mul₀ (by positivity),← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ bp]
    linarith only [r]
  calc
    p^n = ((A^n)⁻¹)^ξ := by
      rw [inv_rpow (by positivity),← rpow_neg (by positivity),
        ← rpow_natCast_mul xp.le,mul_comm (n:ℝ),rpow_mul_natCast xp.le,layerExponent_eq base pos]
    _ ≤ (A*(a/b))^ξ := rpow_le_rpow (by positivity) small hξ.le
    _ = _ := mul_rpow xp.le (by positivity)

end
end KiwiLean.R398.Arm
