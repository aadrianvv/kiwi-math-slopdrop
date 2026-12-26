import KiwiLean.S0003.RadialODE

/-! A bounded negative radial Laplacian gives a quadratic lower
barrier on each compact subball. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Newton

theorem radial_lower {f g h : ℝ → ℝ}
    (F : ∀ r, HasDerivAt f (g r) r) (G : ∀ r, HasDerivAt g (h r) r)
    (d : ℕ) (dp : 0 < d) {R L : ℝ} (rp : 0 ≤ R) (ln : 0 ≤ L)
    (D : ∀ r ∈ Ioo (0:ℝ) R, -L ≤ h r + d * (g r / r)) :
    f 0 - L * R^2 ≤ f R := by
  let W (r : ℝ) := r^d * (g r + L*r)
  let W' (r : ℝ) := d * r^(d-1) * (g r + L*r) + r^d * (h r+L)
  have B (r : ℝ) : HasDerivAt W (W' r) r := by
    simpa [W,W',Pi.mul_def,Pi.pow_def,Pi.add_def] using
      ((hasDerivAt_id' r).pow d).mul ((G r).add ((hasDerivAt_id' r).const_mul L))
  have A : MonotoneOn W (Icc 0 R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := W') (convex_Icc _ _)
    · exact fun r _ => (B r).continuousAt.continuousWithinAt
    · exact fun r _ => (B r).hasDerivWithinAt
    intro r hr
    rw [interior_Icc] at hr
    have p : 0 < r := hr.1
    have T : 0 ≤ h r + d * (g r / r) + (d+1:ℝ)*L := by
      linarith [D r hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) ln]
    have J : r^d = r^(d-1)*r := by rw [← pow_succ,Nat.sub_add_cancel dp]
    refine (mul_nonneg (pow_nonneg p.le d) T).trans (le_of_eq ?_)
    unfold W'
    rw [J]
    field_simp
    ring
  let M := fun r => f r + L*r^2
  have K (r : ℝ) : HasDerivAt M (g r + L*(2*r)) r := by
    simpa [M,Pi.add_def,Pi.pow_def] using
      (F r).add (((hasDerivAt_id' r).pow 2).const_mul L)
  have H : MonotoneOn M (Icc 0 R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => g r + L*(2*r)) (convex_Icc _ _)
    · exact fun r _ => (K r).continuousAt.continuousWithinAt
    · exact fun r _ => (K r).hasDerivWithinAt
    intro r hr
    rw [interior_Icc] at hr
    have p := hr.1
    have q := A (left_mem_Icc.mpr rp) (Ioo_subset_Icc_self hr) p.le
    rw [show W 0 = 0 by simp [W,dp.ne']] at q
    have g0 : 0 ≤ g r + L*r := nonneg_of_mul_nonneg_right q (pow_pos p d)
    linarith [mul_nonneg ln p.le]
  have V := H (left_mem_Icc.mpr rp) (right_mem_Icc.mpr rp) rp
  unfold M at V
  linarith

end Newton
end KiwiLean.S0003
