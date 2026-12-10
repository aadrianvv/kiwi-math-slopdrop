module

public import KiwiLean.Wave39_8Moments

/-! The parity contribution of the high side of the degree-eight cut. -/

@[expose] public section
namespace KiwiLean.Wave39_8

open Finset

private theorem parity_nonneg_certificate (k : ℕ) : 0 ≤ parity k := by
  unfold parity
  split <;> omega

private theorem parity_high_degree {k : ℕ} (hk : 9 ≤ k) :
    10 - (k : ℤ) ≤ parity k := by
  by_cases h : k = 9
  · subst k
    decide
  · exact (show 10 - (k : ℤ) ≤ 0 by omega).trans (parity_nonneg_certificate k)

private theorem parity_high_sum (d : Profile) :
    10 * ((high d 9).card : ℤ) - (degreeTotal d (high d 9) : ℤ) ≤
      ∑ v ∈ high d 9, parity (d v) := by
  have h := sum_le_sum (s := high d 9) (fun v hv => parity_high_degree ((mem_filter.mp hv).2))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm _ (10 : ℤ)] at h
  simpa only [degreeTotal, Nat.cast_sum] using h


/-- A vertex of degree nine contributes one to the high odd count.
Higher degrees can contribute zero but consume more of the total degree. -/
theorem aggregate_oddHigh_lower (d : Profile) (hs : Survives d) :
    96 - 2 * ((low d 8).card : ℤ) - (lowDeficit d 8 : ℤ) ≤ highOdd d 9 := by
  have h := parity_high_sum d
  rw [high_card_cast d 8, high_degreeTotal_cast hs 8] at h
  norm_num at h
  unfold highOdd
  linarith only [h]

/-- The first deficit moment cancels against the second moment's lower
bound, giving a demand that depends only on the size of the low group. -/
theorem aggregate_cutDemand_eight_lower (d : Profile) (hs : Survives d) :
    98 + 3 * ((low d 8).card : ℤ) ≤ cutDemand d 8 (high d 9) := by
  rw [cutDemand_eight hs]
  have hQ : (lowDeficit d 8 : ℤ) ≤ (lowDeficitSquare d 8 : ℤ) := by
    exact_mod_cast lowDeficit_le_square d 8
  linarith only [aggregate_oddHigh_lower d hs, hQ]

#print axioms aggregate_oddHigh_lower
#print axioms aggregate_cutDemand_eight_lower

end KiwiLean.Wave39_8
