import KiwiLean.R406.VorosGrowth
import KiwiLean.R406.VorosReal

/-! Exponentiation identifies the two strip factors with the canonical product on the desired pair of rays. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


open Scaling

variable {E : ℕ → ℝ} (s : Solution (arc (2*α)) (π/5) E)
include s


open Fold

theorem branch_value (β : ℝ) (z : ℂ) (h : ∀ i, (atom β (E i) z).im ≠ 0) :
    Complex.exp (branch β E z) = canonical E (rot β * Complex.exp z) := by
  have H := (log_sum s.pos s.sum β z).hasSum.cexp
  apply HasProd.unique _ (canonical_prod s.pos s.sum _)
  refine H.congr_fun ?_
  intro i
  exact (Complex.exp_log (show atom β (E i) z ≠ 0 from fun e =>
    h i (by rw [e,Complex.zero_im]))).symm

theorem ray_value (x : ℝ) :
    exp (pair E (x+↑(π/5)*Complex.I)).re =
    ‖canonical E (rot (π/5) * ↑(exp x))‖ * ‖canonical E (rot (3*π/5) * ↑(exp x))‖ := by
  let z : ℂ := x+↑(π/5)*Complex.I
  have Z : z ∈ strip α := by
    change |z.im| < α
    simp only [z,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
    rw [abs_of_pos (by positivity)]
    unfold α
    linarith [pi_pos]
  have F (β : ℝ) : rot β * Complex.exp z = rot (β+π/5) * ↑(exp x) := by
    rw [rot_add,Complex.ofReal_exp]
    unfold z
    rw [Complex.exp_add]
    unfold rot
    ring
  have B : rot (-α+π/5) * ↑(exp x) = conj (rot (π/5) * ↑(exp x)) := by
    rw [show -α+π/5 = -(π/5) by unfold α;ring,rot_neg,map_mul,Complex.conj_ofReal]
  change exp (pair E z).re = _
  rw [←Complex.norm_exp,pair,Complex.exp_add,norm_mul,
    branch_value s α z (fun i => (atom_top (s.pos i) Z).ne),
    branch_value s (-α) z (fun i => (atom_bottom (s.pos i) Z).ne'),
    F,F,show α+π/5 = 3*π/5 by unfold α;ring,B,s.canonical_conj,Complex.norm_conj,mul_comm]

end Voros
end KiwiLean.R406
