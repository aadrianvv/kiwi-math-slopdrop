import Mathlib.Analysis.SpecificLimits.Normed

/-! A uniform geometric bound for the convolution of two decaying errors. -/
namespace KiwiLean.P4a.BlockProduct

open Finset
open scoped BigOperators

theorem geometric_convolution {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 < ρ)
    (haρ : a < ρ) (hbρ : b ≤ ρ) (n : ℕ) :
    (∑ j ∈ range n, a^j * b^(n-1-j)) ≤ ρ^(n-1) * (1-a/ρ)⁻¹ := by
  let c := a / ρ
  have hc : 0 ≤ c := div_nonneg ha hρ.le
  have hc' : c < 1 := (div_lt_one hρ).mpr haρ
  have hca : c * ρ = a := div_mul_cancel₀ _ hρ.ne'
  calc
    (∑ j ∈ range n, a^j * b^(n-1-j)) ≤
        ∑ j ∈ range n, c^j * ρ^(n-1) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      calc
        a^j * b^(n-1-j) ≤ a^j * ρ^(n-1-j) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbρ _) (pow_nonneg ha _)
        _ = c^j * ρ^(n-1) := by
          rw [← hca, mul_pow, mul_assoc, ← pow_add]
          congr 2
          omega
    _ = ρ^(n-1) * ∑ j ∈ range n, c^j := by rw [← sum_mul, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ.le _)
      rw [← tsum_geometric_of_lt_one hc hc']
      exact Summable.sum_le_tsum (range n) (fun j _ => pow_nonneg hc j)
        (summable_geometric_of_lt_one hc hc')

end KiwiLean.P4a.BlockProduct

#print axioms KiwiLean.P4a.BlockProduct.geometric_convolution
