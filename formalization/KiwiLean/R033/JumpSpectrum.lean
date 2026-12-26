import Mathlib.Analysis.Matrix.Spectrum
import KiwiLean.R033.JumpMatrix

/-! Every eigenvalue of the killed jump operator lies in the open unit interval in absolute value. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

open Matrix

theorem jump_hermitian (n : ℕ) (h : ℝ) : (jumpMatrix n h).IsHermitian := by
  ext i j
  simp [jumpMatrix,Nat.dist_comm j.val i.val]

theorem jump_eigenvalue_lt (n : ℕ) {h : ℝ} (hp : 0 < h) (i : Fin n) :
    |(jump_hermitian n h).eigenvalues i| < 1 := by
  let A := jumpMatrix n h
  let U := jump_hermitian n h
  let v : Fin n → ℝ := U.eigenvectorBasis i
  have nv : ∃ k, v k ≠ 0 := by
    by_contra! hz
    have eq : U.eigenvectorBasis i = 0 := by ext k; exact hz k
    exact U.eigenvectorBasis.orthonormal.ne_zero i eq
  obtain ⟨k,hk⟩ := nv
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun l => |v l|)
    ⟨k,Finset.mem_univ _⟩
  have pos : 0 < |v j| := (abs_pos.mpr hk).trans_le (hj _ (Finset.mem_univ _))
  have eq : ∑ l, A j l * v l = U.eigenvalues i * v j :=
    congrFun (U.mulVec_eigenvectorBasis i) j
  apply (mul_lt_mul_iff_left₀ pos).mp
  rw [one_mul,← abs_mul,← eq]
  refine (Finset.abs_sum_le_sum_abs ..).trans_lt ?_
  calc
    _ ≤ ∑ l, A j l * |v j| := by
      refine Finset.sum_le_sum fun l hl => ?_
      have p : 0 < A j l := jumpWeight_pos hp _
      rw [abs_mul,abs_of_pos p]
      exact mul_le_mul_of_nonneg_left (hj l hl) p.le
    _ < _ := by
      rw [← Finset.sum_mul]
      exact mul_lt_of_lt_one_left pos (jumpMatrix_row_lt n hp j)

#print axioms jump_eigenvalue_lt
end KiwiLean.R033
