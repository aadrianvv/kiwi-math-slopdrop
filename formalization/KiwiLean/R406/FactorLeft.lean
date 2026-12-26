import KiwiLean.R406.FactorSequence
import KiwiLean.R406.FactorSum

/-! Radial lower estimates for each conjugate pair and its finite products. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

theorem left_factor {u : ℂ} (e : ‖u‖ = 1) (r t : ℝ) :
    1 + (r * u.re) * t⁻¹ ≤ ‖1 - (-(r:ℂ))/(u*t)‖ := by
  have inv : u⁻¹ = conj u := inv_eq_of_mul_eq_one_right (by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,e];simp)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [neg_div,sub_neg_eq_add,div_mul_eq_div_div,div_eq_mul_inv (r:ℂ) u,inv,
    Complex.add_re,Complex.one_re,Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,
    Complex.conj_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv]

namespace Paired
variable {u : ℂ} (G : Paired u)
include G

theorem pair_left {r t : ℝ} (rp : 0 < r) (tp : 0 < t) :
    (1+(r*u.re)*t⁻¹)^2 ≤ ‖pair (u*t) (-(r:ℂ))‖ := by
  rw [pair,norm_mul,sq,map_mul,Complex.conj_ofReal]
  have p := G.right
  refine mul_le_mul (left_factor G.unit r t) ?_ (by positivity) (norm_nonneg _)
  simpa using left_factor (u:=conj u) (by simpa using G.unit) r t

theorem sum_le_product (n : ℕ) {r : ℝ} (hr : 0 < r) :
    1 + r * ∑ i ∈ Finset.range n, (G.E i)⁻¹ ≤
      ∏ i ∈ Finset.range n, (1 + r * (G.E i)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have p := G.positive n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    have s := Finset.sum_nonneg (s := Finset.range n) fun i _ => (inv_pos.mpr (G.positive i)).le
    rw [mul_add,←add_assoc, mul_one_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by nlinarith))

theorem sum_control (n : ℕ) {r : ℝ} (rp : 0 < r) :
    1 + (r*u.re) * ∑ i ∈ Finset.range n, (G.E i)⁻¹ ≤
      ∏ i ∈ Finset.range n, ‖pair (u*G.E i) (-(r:ℂ))‖ := by
  have p := G.right
  refine (G.sum_le_product n (mul_pos rp p)).trans (Finset.prod_le_prod₀ ?_ ?_)
  · intro i _
    have ep := G.positive i
    positivity
  · intro i _
    have ep := G.positive i
    refine le_trans ?_ (G.pair_left rp ep)
    have a : 0 ≤ r * u.re * (G.E i)⁻¹ := by positivity
    nlinarith [sq_nonneg (r * u.re * (G.E i)⁻¹)]

end Paired
end Fold
end KiwiLean.R406
