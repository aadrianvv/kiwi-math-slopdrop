import KiwiLean.R406.FactorRadial
import KiwiLean.R406.FactorPowers

/-! The folded product preserves growth order and retains the exact zero multiplicity at the origin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

namespace Paired
variable {u : ℂ} (G : Paired u)
theorem order_product {ρ : ℝ} (h : MinimalType G.f) (o : OrderAtMost G.f ρ) :
    OrderAtMost (fun z => canonical G.E z ^ 2) ρ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/u.re)
  have no := (div_lt_iff₀ G.right).mp hn
  have b := (o.mul (OrderAtMost.scalar (G.f 0)⁻¹)).powers n
  intro c hc
  obtain ⟨M,mp,bM⟩ := b c hc
  refine ⟨M,mp,fun z => ?_⟩
  have q := bM (-(‖z‖:ℂ))
  dsimp only at q ⊢
  rw [←div_eq_mul_inv,norm_pow,norm_neg,norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] at q
  rw [norm_pow]
  exact (G.radial_bound h z n no.le).trans q

def foldedFactor (m : ℕ) (z : ℂ) := G.f 0 * z^m * canonical G.E z ^ 2

theorem folded_eq (h : MinimalType G.f) (m : ℕ) (z : ℂ) :
    G.foldedFactor m (u*z) * G.foldedFactor m (conj u*z) = (z^m * G.f z)^2 := by
  have inv : u * conj u = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,G.unit];simp
  unfold foldedFactor
  rw [G.folded h z,mul_pow u,mul_pow (conj u)]
  have a : u^m * conj u^m = 1 := by rw [←mul_pow,inv,one_pow]
  linear_combination ((G.f 0)^2 * (z^m)^2 * (canonical G.E (u*z))^2 *
    (canonical G.E (conj u*z))^2) * a

theorem folded_entire (h : MinimalType G.f) (m : ℕ) :
    Differentiable ℂ (G.foldedFactor m) := by
  have := canonical_entire G.positive (G.reciprocal_sum h)
  unfold foldedFactor; fun_prop

theorem folded_order {ρ : ℝ} (p : 0 ≤ ρ) (h : MinimalType G.f)
    (o : OrderAtMost G.f ρ) (m : ℕ) : OrderAtMost (G.foldedFactor m) ρ :=
  ((OrderAtMost.scalar _).mul ((OrderAtMost.base p).powers m)).mul (G.order_product h o)

theorem folded_axis (h : MinimalType G.f) (m : ℕ) (z : ℂ) (e : G.foldedFactor m z = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  by_cases hz : z = 0
  · exact ⟨0,le_rfl,by rw [hz,Complex.ofReal_zero]⟩
  have b := (mul_eq_zero.mp e).resolve_left (mul_ne_zero G.origin (pow_ne_zero m hz))
  obtain ⟨n,en⟩ := canonical_root G.positive (G.reciprocal_sum h) (eq_zero_of_pow_eq_zero b)
  exact ⟨G.E n,(G.positive n).le,en⟩

end Paired
end Fold
end KiwiLean.R406
