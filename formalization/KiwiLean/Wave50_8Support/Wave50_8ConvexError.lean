module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace KiwiLean.Wave50_8

/-- A positive ribbon decomposition transfers uniform irreducible bounds
to every normalized exact-descent correction. The actual character theory
supplies the nonnegative decomposition, not this inequality. -/
theorem normalized_positive_combination {ι : Type*} (s : Finset ι)
    (weight degree err : ι → ℝ) (B : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ weight i)
    (hb : ∀ i ∈ s, |err i| ≤ B * degree i)
    (hd : 0 < ∑ i ∈ s, weight i * degree i) :
    |(∑ i ∈ s, weight i * err i) / (∑ i ∈ s, weight i * degree i)| ≤ B := by
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  calc
    |∑ i ∈ s, weight i * err i| ≤ ∑ i ∈ s, |weight i * err i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, B * (weight i * degree i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (hw i hi),mul_left_comm B]
      exact mul_le_mul_of_nonneg_left (hb i hi) (hw i hi)
    _ = _ := (Finset.mul_sum s _ B).symm

/-- Exact odds: the witness and upper bound determine the maximum,
regardless of tie multiplicity. -/
theorem exact_max_of_upper_and_witness {ι : Type*} (s : Finset ι)
    (score : ι → ℝ) (w : ι) (hw : w ∈ s) (M : ℝ)
    (hUpper : ∀ i ∈ s, score i ≤ M) (hWitness : score w = M) :
    s.sup' ⟨w,hw⟩ score = M := by
  apply le_antisymm (Finset.sup'_le _ _ hUpper)
  rw [← hWitness]
  exact Finset.le_sup' score hw

#print axioms normalized_positive_combination
#print axioms exact_max_of_upper_and_witness
end KiwiLean.Wave50_8
