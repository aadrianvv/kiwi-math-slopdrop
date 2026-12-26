import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! Exact dyadic shell series constant for subcritical inverse-power
integrals. Here d=p+k and k>0. -/
namespace KiwiLean.S0003
open scoped ENNReal
noncomputable section

theorem dyadic_term_factor (p k j : ℕ) (R C : ℝ) (hR : 0 < R) :
    (((2:ℝ)^(j+1)/R)^p * (C*(R/(2:ℝ)^j)^(p+k))) =
      C*2^p*R^k*(((1:ℝ)/2)^k)^j := by
  have hh : (((1:ℝ)/2)^k)^j = 1/((2:ℝ)^j)^k := by
    rw [←pow_mul,mul_comm k j,pow_mul,div_pow,one_pow,div_pow,one_pow]
  rw [hh]
  simp only [pow_succ,div_pow,mul_pow,pow_add]
  field_simp [hR.ne']

theorem dyadic_series_sum (p k : ℕ) (hk : 0 < k) (R C : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C) :
    (∑' j : ℕ, ENNReal.ofReal (((2:ℝ)^(j+1)/R)^p * (C*(R/(2:ℝ)^j)^(p+k)))) =
      ENNReal.ofReal (C*2^p*R^k/(1-((1:ℝ)/2)^k)) := by
  let q : ℝ := ((1:ℝ)/2)^k
  let A : ℝ := C*2^p*R^k
  have hq0 : 0 ≤ q := by dsimp [q];positivity
  have hq1 : q < 1 := by
    dsimp [q]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
  have hA : 0 ≤ A := by dsimp [A];positivity
  simp_rw [dyadic_term_factor p k _ R C hR]
  change (∑' j : ℕ, ENNReal.ofReal (A*q^j)) = ENNReal.ofReal (A/(1-q))
  have hs : Summable (fun j : ℕ => A*q^j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left A
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hA (pow_nonneg hq0 _)) hs,
    tsum_mul_left,tsum_geometric_of_lt_one hq0 hq1,div_eq_mul_inv]

#print axioms dyadic_term_factor
#print axioms dyadic_series_sum
end
end KiwiLean.S0003
