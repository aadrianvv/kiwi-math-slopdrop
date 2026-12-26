import KiwiLean.R406.FactorCanonical
import KiwiLean.R406.FactorRadius

/-! The paired factorization reduces a function with zeros on two rays to a single product on the positive real axis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

namespace Paired
variable {u : ℂ} (G : Paired u)
theorem pair_formula (z : ℂ) (i : ℕ) :
    pair (u*G.E i) z = (1 - (u*z)/(G.E i:ℂ)) * (1-(conj u*z)/(G.E i:ℂ)) := by
  have inv : u⁻¹ = conj u := inv_eq_of_mul_eq_one_right (by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,G.unit];simp)
  have inv' : (conj u)⁻¹ = u := by rw [←inv,inv_inv]
  rw [pair,map_mul,Complex.conj_ofReal,div_mul_eq_div_div,div_mul_eq_div_div,
    div_eq_mul_inv z u,div_eq_mul_inv z (conj u),inv,inv',mul_comm z u,
    mul_comm z (conj u),mul_comm]

theorem folded (h : MinimalType G.f) (z : ℂ) :
    G.f z = G.f 0 * (canonical G.E (u*z) * canonical G.E (conj u*z)) := by
  have a := canonical_prod G.positive (G.reciprocal_sum h)
  have b : HasProd (fun i => pair (u*G.E i) z)
      (canonical G.E (u*z) * canonical G.E (conj u*z)) :=
    ((a (u*z)).mul (a (conj u*z))).congr_fun (G.pair_formula z)
  have t := (G.tail_limit h z).mul b.tendsto_prod_nat
  exact tendsto_nhds_unique (tendsto_const_nhds.congr
    (fun n => (G.finite_product n z).trans (mul_comm _ _))) t

end Paired
end Fold
end KiwiLean.R406
