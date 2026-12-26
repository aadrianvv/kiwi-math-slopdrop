import KiwiLean.R406.FactorFold

/-! The growth of the single folded product is controlled by the original on the negative axis. A fixed integer power absorbs the angle loss. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

namespace Paired
variable {u : ℂ} (G : Paired u)
include G

theorem single_le {t : ℝ} (tp : 0 < t) (z : ℂ) (n : ℕ) (nle : 1 ≤ n*u.re) :
    ‖1 - z/(t:ℂ)‖^2 ≤ ‖pair (u*t) (-(‖z‖:ℂ))‖^n := by
  by_cases hz : z = 0
  · simp [hz,pair]
  have zp := norm_pos_iff.mpr hz
  have up := G.right
  have a : ‖1 - z/(t:ℂ)‖ ≤ (1+(‖z‖*u.re)*t⁻¹)^n := by
    refine (norm_sub_le _ _).trans (le_trans ?_ (one_add_mul_le_pow (by
      have : 0 ≤ (‖z‖*u.re)*t⁻¹ := by positivity
      linarith) _))
    rw [norm_one,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos tp,div_eq_mul_inv]
    have b := mul_le_mul_of_nonneg_right nle (by positivity : 0 ≤ ‖z‖*t⁻¹)
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  rw [←pow_mul,mul_comm n, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (G.pair_left zp tp) n

theorem product_pair (h : MinimalType G.f) (z : ℂ) :
    HasProd (fun i => pair (u*G.E i) z) (G.f z / G.f 0) := by
  have a := canonical_prod G.positive (G.reciprocal_sum h)
  rw [G.folded h z,mul_div_cancel_left₀ _ G.origin]
  exact ((a (u*z)).mul (a (conj u*z))).congr_fun (G.pair_formula z)

theorem radial_bound (h : MinimalType G.f) (z : ℂ) (n : ℕ) (nle : 1 ≤ n*u.re) :
    ‖canonical G.E z‖^2 ≤ ‖G.f (-(‖z‖:ℂ)) / G.f 0‖^n := by
  have b := (G.product_pair h (-(‖z‖:ℂ))).norm.tendsto_prod_nat
  have a := (canonical_prod G.positive (G.reciprocal_sum h) z).norm.tendsto_prod_nat
  apply le_of_tendsto_of_tendsto (a.pow 2) (b.pow n)
  refine Eventually.of_forall fun m => ?_
  simp only [←Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ =>
    G.single_le (G.positive i) z n nle)

end Paired
end Fold
end KiwiLean.R406
