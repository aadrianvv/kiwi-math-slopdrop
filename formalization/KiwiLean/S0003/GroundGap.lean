import KiwiLean.S0003.RayleighForm

/-! The second-mode gap, proved on the form domain. A linear
combination of a ground state and any orthogonal competitor has
mean zero, so the ambient Poincaré inequality controls that
competitor at the original spectral gap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
open scoped RealInnerProductSpace
namespace Rayleigh

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A weak first eigenfunction with normalized L² mass V. -/
structure Ground (Q : Form F) (K : Submodule ℝ F) where
  φ : F
  trace : φ ∈ K
  mass : ‖φ‖^2 = Q.V
  first : Q.energy φ = bottom Q K * Q.V
  weak : ∀ f ∈ K, ∀ t : ℝ, Q.energy (f+t • φ) =
    Q.energy f + 2*t*bottom Q K*⟪f,φ⟫ + t^2 * Q.energy φ
  inner_mean : ∀ f, ⟪Q.one,f⟫ = Q.V * Q.mean f

namespace Ground

variable {Q : Form F} {K : Submodule ℝ F} (h : Ground Q K)

include h in
lemma rate_nn : 0 ≤ bottom Q K := nonneg_of_mul_nonneg_left
  (h.first ▸ Q.nn h.φ : 0 ≤ bottom Q K * Q.V) Q.vol

lemma gap_ne (l : bottom Q K < Q.g) : Q.mean h.φ ≠ 0 := by
  intro e
  have B := Q.poincare h.φ
  rw [h.mass,e,h.first,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at B
  exact (not_le_of_gt (mul_lt_mul_of_pos_right l Q.vol))
    (by simpa only [mul_comm Q.V] using (le_div_iff₀ Q.gap).mp B)

lemma mean_residual :
    ‖Q.one - Q.mean h.φ • h.φ‖^2 ≤ Q.V * bottom Q K / Q.g := by
  have H := Q.poincare h.φ
  have W := h.inner_mean Q.one
  rw [real_inner_self_eq_norm_sq,Q.normalized,mul_one] at W
  rw [h.mass,h.first] at H
  rw [norm_sub_sq_real,W,real_inner_smul_right,h.inner_mean,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,h.mass,mul_comm Q.V (bottom Q K)]
  linarith

lemma orthogonal_gap (l : bottom Q K < Q.g)
    {f : F} (b : f ∈ K) (e : ⟪f,h.φ⟫ = 0) : Q.g * ‖f‖^2 ≤ Q.energy f := by
  let t := -(Q.mean f) / Q.mean h.φ
  have M : Q.mean (f+t • h.φ) = 0 := by
    rw [map_add,map_smul,smul_eq_mul,show t * Q.mean h.φ = -Q.mean f from
      div_mul_cancel₀ _ (h.gap_ne l),add_neg_cancel]
  have B := Q.poincare (f+t • h.φ)
  rw [M,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,h.weak f b,e,mul_zero,
    add_zero,h.first,norm_add_sq_real,real_inner_smul_right,e,mul_zero,mul_zero,add_zero,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,h.mass] at B
  have G := mul_le_mul_of_nonneg_left l.le (mul_nonneg (sq_nonneg t) Q.vol.le)
  linarith [(le_div_iff₀ Q.gap).mp B]

end Ground
end Rayleigh
end KiwiLean.S0003
