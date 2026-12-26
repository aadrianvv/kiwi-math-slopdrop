import KiwiLean.R033.BlockSqrtPrice
/-! Eventual dyadic Brownian cell budget. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem log_smaller_than_root_N (γ:ℝ):∀ᶠ i:ℕ in atTop,((i:ℝ)+1)^γ≤sqrt ((2:ℝ)^i):=by
  filter_upwards [eventually_mesh_log γ] with i h
  apply h.trans
  apply Real.le_sqrt_of_sq_le
  have K:1≤(meshSize i:ℝ):=by exact_mod_cast (dyadic_group_geometry i).2.1
  have L:(meshSize i:ℝ)^96≤(groupLength i:ℝ):=by exact_mod_cast (dyadic_group_geometry i).2.2.1
  have N:groupLength i≤2^i:=by unfold groupLength;exact Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  rw [←pow_mul]
  exact ((pow_le_pow_right₀ K (by norm_num:2*2≤96)).trans L).trans (by exact_mod_cast N)

theorem dyadic_cell_price {N S M:ℝ}(np:0<N)(sp:0<S)(m0:0≤M)(short:S≤sqrt N):
    sqrt (2*N*M)≤sqrt (2*M)*N/S:=by
  rw [show 2*N*M=2*M*N by ring,Real.sqrt_mul (mul_nonneg (by norm_num) m0)]
  apply (le_div_iff₀ sp).2
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left short (sqrt_nonneg N)).trans_eq (Real.mul_self_sqrt np.le)

#print axioms log_smaller_than_root_N
#print axioms dyadic_cell_price
end KiwiLean.R033
