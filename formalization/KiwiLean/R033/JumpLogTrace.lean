import KiwiLean.R033.JumpSpectrum

/-! The logarithm of the walk determinant as a convergent sum of return traces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

open Matrix Unitary

theorem jump_trace (n : ℕ) (h : ℝ) (k : ℕ) :
    Matrix.trace (jumpMatrix n h ^ k) = ∑ i, (jump_hermitian n h).eigenvalues i ^ k := by
  let H := jump_hermitian n h
  conv_lhs =>
    rw [H.spectral_theorem,← map_pow,diagonal_pow,conjStarAlgAut_apply,trace_mul_cycle,
      coe_star_mul_self,one_mul,trace_diagonal]
  simp

theorem jump_det (n : ℕ) (h : ℝ) :
    (1-jumpMatrix n h).det = ∏ i, (1 - (jump_hermitian n h).eigenvalues i) := by
  let H := jump_hermitian n h
  conv_lhs =>
    rw [H.spectral_theorem,conjStarAlgAut_apply,det_one_sub_mul_comm,←mul_assoc,
      coe_star_mul_self,one_mul,←diagonal_one,diagonal_sub,det_diagonal]
  simp

theorem jump_det_pos (n : ℕ) {h : ℝ} (hp : 0 < h) : 0 < (1-jumpMatrix n h).det := by
  rw [jump_det]
  exact Finset.prod_pos fun i _ => sub_pos.mpr ((le_abs_self _).trans_lt (jump_eigenvalue_lt n hp i))

theorem jump_log_trace (n : ℕ) {h : ℝ} (hp : 0 < h) :
    HasSum (fun m : ℕ => Matrix.trace (jumpMatrix n h ^ (m+1)) / (m+1))
      (-log (1 - jumpMatrix n h).det) := by
  have sm (i : Fin n) := Real.hasSum_pow_div_log_of_abs_lt_one (jump_eigenvalue_lt n hp i)
  have pos (i : Fin n) : 0 < 1 - (jump_hermitian n h).eigenvalues i :=
    sub_pos.mpr ((le_abs_self _).trans_lt (jump_eigenvalue_lt n hp i))
  rw [jump_det,Real.log_prod (fun i _ => (pos i).ne'),← Finset.sum_neg_distrib]
  simp_rw [jump_trace,Finset.sum_div]
  exact hasSum_sum fun i _ => sm i

#print axioms jump_log_trace
end KiwiLean.R033
