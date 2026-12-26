import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace KiwiLean.R405
noncomputable section

/-- The derivative of the literal ramified holomorphic coordinate power. -/
theorem power_chart_deriv (m : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => w^m) ((m:ℂ)*z^(m-1)) z := by
  exact hasDerivAt_pow m z

/-- A bounded smooth length-density in the lifted power chart descends to
exactly an integrable cone singularity of exponent 1/m−1. The equality or
bound on the left is the actual derivative of w=z^m, rather than a
hypothesis about the resulting exponent. -/
theorem power_chart_cone_density {m : ℕ} (hm : 0<m) {z : ℂ} (hz : z≠0)
    {B ρ : ℝ} (h : ρ * ‖(m:ℂ)*z^(m-1)‖≤B) :
    ρ ≤ (B/(m:ℝ))*‖z^m‖^((1/(m:ℝ))-1) := by
  have hm' : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hr : 0<‖z‖ := norm_pos_iff.mpr hz
  have hpow : 0<‖z‖^(m-1) := pow_pos hr _
  have he : ‖z^m‖^((1/(m:ℝ))-1) = (‖z‖^(m-1))⁻¹ := by
    rw [norm_pow,← Real.rpow_natCast_mul (norm_nonneg z)]
    have he' : (m:ℝ)*(1/(m:ℝ)-1)= -((m-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm.ne'),Nat.cast_one]
      field_simp [hm'.ne']
      ring
    rw [he',Real.rpow_neg (norm_nonneg z),Real.rpow_natCast]
  rw [norm_mul,Complex.norm_natCast,norm_pow] at h
  rw [he,← div_eq_mul_inv,div_div]
  exact (le_div_iff₀ (mul_pos hm' hpow)).mpr h

/-- Every finite positive ramification order produces an exponent strictly
larger than −1, including the unramified order 1. -/
theorem cone_exponent_range (m : ℕ) (hm : 0<m) :
    -1 < (1/(m:ℝ))-1 ∧ (1/(m:ℝ))-1≤0 := by
  have hn : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have hh : (1:ℝ)≤m := by exact_mod_cast (show 1≤m from hm)
  exact ⟨by linarith [one_div_pos.mpr hn],sub_nonpos.mpr ((div_le_iff₀ hn).mpr (by simpa using hh))⟩

#print axioms power_chart_deriv
#print axioms power_chart_cone_density
#print axioms cone_exponent_range
end
end KiwiLean.R405
