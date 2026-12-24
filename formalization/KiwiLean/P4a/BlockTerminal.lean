import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The projection term sees only the terminal pairing. A terminal
conditional probability need not converge in all of L². -/
namespace KiwiLean.P4a.BlockProduct

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem terminal_pair_error (A L : V →L[ℝ] V) (x v : V)
    {α β C d : ℝ} (hd : 0 < d)
    (hA : ‖A-L‖ ≤ α) (hv : ‖v‖ ≤ 1)
    (hL : |⟪x,L v⟫ - d*C| ≤ β) :
    |⟪x,A v⟫ / d - C| ≤ (‖x‖ * α + β) / d := by
  have hide : ⟪x,A v⟫ - d*C =
      ⟪x,(A-L) v⟫ + (⟪x,L v⟫ - d*C) := by
    rw [sub_apply, inner_sub_right]
    ring
  have hnorm : |⟪x,(A-L) v⟫| ≤ ‖x‖ * α := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((A-L).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg (A-L))).trans (by simpa using hA))
  rw [div_sub' hd.ne', abs_div, abs_of_pos hd, hide]
  exact div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add hnorm hL)) hd.le

end KiwiLean.P4a.BlockProduct

#print axioms KiwiLean.P4a.BlockProduct.terminal_pair_error
