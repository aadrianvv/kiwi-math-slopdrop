import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! The exact relative Stirling estimate for a fixed number of growing parts.
No uniformity in the number of parts is used. -/
namespace KiwiLean.P6b
open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

def stirlingModel (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n

theorem factorial_div_stirlingModel :
    Tendsto (fun n : ℕ ↦ (n.factorial : ℝ) / stirlingModel n) atTop (𝓝 1) := by
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  convert Stirling.tendsto_stirlingSeq_sqrt_pi.div tendsto_const_nhds hp using 1
  · ext n
    simp only [stirlingModel, Stirling.stirlingSeq, Pi.div_apply]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (n : ℝ))]
    ring
  · rw [div_self hp]

/-- Divide the estimated multinomial volume by its Stirling-model volume.
It tends to one as long as every part and the total tend to infinity. -/
theorem factorial_product_relative {I : Type*} [Fintype I] (v : ℕ → I → ℕ)
    (n : ℕ → ℕ) (hv : ∀ i, Tendsto (fun j ↦ v j i) atTop atTop)
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun j ↦ (∏ i, ((v j i).factorial : ℝ) / stirlingModel (v j i)) /
      ((n j).factorial / stirlingModel (n j))) atTop (𝓝 1) := by
  classical
  have hp := tendsto_finsetProd (univ : Finset I)
    (fun i (_ : i ∈ (univ : Finset I)) ↦ factorial_div_stirlingModel.comp (hv i))
  have hd := hp.div (factorial_div_stirlingModel.comp hn) (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [show (∏ _i : I, (1 : ℝ)) / 1 = 1 by simp] at hd
  exact hd

/-- The factorial quotient divided by its explicit leading approximation. -/
theorem factorial_ratio_relative {I : Type*} [Fintype I] (v : ℕ → I → ℕ)
    (n : ℕ → ℕ) (hv : ∀ i, Tendsto (fun j ↦ v j i) atTop atTop)
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun j ↦ ((∏ i, ((v j i).factorial : ℝ)) / (n j).factorial) /
      ((∏ i, stirlingModel (v j i)) / stirlingModel (n j))) atTop (𝓝 1) := by
  convert factorial_product_relative v n hv hn using 1
  ext j
  rw [Finset.prod_div_distrib]
  ring

/-- The exponential terms in the Stirling quotient cancel exactly.
The remaining powers are the individual mass fractions. -/
theorem stirlingModel_ratio_eq {I : Type*} [Fintype I] (v : I → ℕ)
    (n : ℕ) (hn : 0 < n) (hv : ∑ i, v i = n) :
    (∏ i, stirlingModel (v i)) / stirlingModel n =
      ((∏ i, Real.sqrt (2 * (v i : ℝ) * Real.pi)) /
        Real.sqrt (2 * (n : ℝ) * Real.pi)) *
      ∏ i, ((v i : ℝ) / n) ^ (v i) := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hE : Real.exp 1 ≠ 0 := by positivity
  have H (i : I) : (v i : ℝ) / Real.exp 1 =
      ((v i : ℝ) / n) * ((n : ℝ) / Real.exp 1) := by field_simp
  have hs : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  unfold stirlingModel
  rw [Finset.prod_mul_distrib]
  conv_lhs =>
    congr
    · congr
      · skip
      · arg 2
        intro i
        rw [H i, mul_pow]
    · skip
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hv]
  field_simp
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ring

/-- The exponentially small multiplier is the negative entropy exponent.
This identity is on the interior: all part proportions are positive. -/
theorem mass_power_eq_exp {I : Type*} [Fintype I] (v : I → ℕ) {n : ℕ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) :
    (∏ i, ((v i : ℝ) / n) ^ (v i)) =
      Real.exp ((n : ℝ) * ∑ i, ((v i : ℝ) / n) * Real.log ((v i : ℝ) / n)) := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  have hi : 0 < (v i : ℝ) := by exact_mod_cast hv i
  have h : (n : ℝ) * ((v i : ℝ) / n * Real.log ((v i : ℝ) / n)) =
      (v i : ℝ) * Real.log ((v i : ℝ) / n) := by field_simp
  rw [h, Real.exp_nat_mul, Real.exp_log (by positivity)]

#print axioms mass_power_eq_exp

#print axioms stirlingModel_ratio_eq

#print axioms factorial_ratio_relative

#print axioms factorial_product_relative
end
end KiwiLean.P6b
