import KiwiLean.R406.VorosBranch

/-! The sum of the two branches is analytic with at most exponential growth of its imaginary part. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


open Scaling

variable {E : ℕ → ℝ} (s : Solution (arc (2*α)) (π/5) E)
include s


def pair (E : ℕ → ℝ) (z : ℂ) := branch α E z + branch (-α) E z

theorem pair_diff : DifferentiableOn ℂ (pair E) (strip α) := by
  intro z hz
  exact ((branch_diff s.pos s.sum α z (fun i => Or.inr (atom_top (s.pos i) hz).ne)).add
    (branch_diff s.pos s.sum (-α) z (fun i => Or.inr (atom_bottom (s.pos i) hz).ne'))).differentiableWithinAt

theorem branch_bound (β : ℝ) (z : ℂ) :
    |(branch β E z).im| ≤ ((2*π+2) * (∑' i, (E i)⁻¹)) * exp z.re := by
  have H := Complex.hasSum_im (log_sum s.pos s.sum β z).hasSum
  change |(∑' i, Complex.log (atom β (E i) z)).im| ≤ _
  rw [←H.tsum_eq,←Real.norm_eq_abs]
  have F := ((s.sum.mul_left (exp z.re)).mul_left (2*π+2))
  refine (norm_tsum_le_tsum_norm H.summable.norm).trans ?_
  have N := H.summable.norm.tsum_le_tsum
    (fun i => by rw [Real.norm_eq_abs]; exact atom_arg β (s.pos i) z) F
  apply N.trans
  rw [tsum_mul_left,tsum_mul_left]
  exact le_of_eq (by ring)

theorem pair_growth : ∃ A : ℝ, 0 < A ∧ ∀ z ∈ strip α, |(pair E z).im| ≤ A * exp z.re := by
  let C := (2*π+2) * (∑' i, (E i)⁻¹)
  have h : 0 ≤ ∑' i, (E i)⁻¹ := tsum_nonneg fun i => (inv_pos.mpr (s.pos i)).le
  have B : 0 ≤ C := by unfold C; positivity
  refine ⟨C+C+1,by positivity,fun z _ => ?_⟩
  rw [pair,Complex.add_im]
  apply (abs_add_le _ _).trans
  apply (add_le_add (branch_bound s α z) (branch_bound s (-α) z)).trans
  change C * _ + C * _ ≤ _
  rw [add_mul,add_mul]
  exact le_add_of_nonneg_right (by positivity)

end Voros
end KiwiLean.R406
