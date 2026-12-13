import KiwiLean.P11a.UpperCount
import Mathlib.Algebra.BigOperators.Intervals

/-! Combine the upper counts over factor profiles. The square-slot mass
bound supplies the saving for repeated primes in the middle interval. -/

namespace KiwiLean.P11a
open Finset Filter
open scoped BigOperators

/-- Count a union over all allowed profiles; no disjointness is assumed. -/
theorem finalPrimeProfileUnion_card_le :
    ∀ᶠ z : ℝ in atTop, ∀ (x : ℕ) (profiles : Finset (List FactorSlot)),
      (∀ ss ∈ profiles, ∀ s ∈ ss, ∀ a ∈ s.1, 0 < a) →
      ((profiles.biUnion (factorCover (finalPrimeFibre x (z ^ (1 / 20 : ℝ))) 1)).card : ℝ) ≤
        (20 * (Real.log 4 + 1) * x / Real.log z) *
          ∑ ss ∈ profiles, (ss.map slotMass).prod := by
  filter_upwards [finalPrimeCover_card_le] with z hz x profiles hp
  calc
    _ ≤ ∑ ss ∈ profiles,
        ((factorCover (finalPrimeFibre x (z ^ (1 / 20 : ℝ))) 1 ss).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ ss ∈ profiles, (20 * (Real.log 4 + 1) * x / Real.log z) *
          (ss.map slotMass).prod := sum_le_sum fun ss hs => hz x ss (hp ss hs)
    _ = _ := (mul_sum ..).symm

/-- The reciprocal-square tail is bounded by the telescoping majorant
(1/(p-1) - 1/p). The bound holds even if all integers are allowed. -/
theorem inverse_square_Ioc_le {y z : ℕ} (hy : 0 < y) :
    (∑ p ∈ Ioc y z, ((p : ℝ) ^ 2)⁻¹) ≤ (y : ℝ)⁻¹ := by
  by_cases hyz : y ≤ z
  · have aux : ∀ t : ℕ, y ≤ t →
        (∑ p ∈ Ioc y t, ((p : ℝ) ^ 2)⁻¹) ≤ (y : ℝ)⁻¹ - (t : ℝ)⁻¹ := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => simp
      | succ t ht ih =>
        rw [sum_Ioc_succ_top ht]
        have htR : 0 < (t : ℝ) := by exact_mod_cast hy.trans_le ht
        have h1 : (0 : ℝ) < t + 1 := by positivity
        have hstep : (((t : ℝ) + 1) ^ 2)⁻¹ ≤ (t : ℝ)⁻¹ - ((t : ℝ) + 1)⁻¹ := by
          calc
            _ ≤ ((t : ℝ) * ((t : ℝ) + 1))⁻¹ :=
              inv_anti₀ (mul_pos htR h1) (by nlinarith)
            _ = _ := by field_simp; ring
        rw [Nat.cast_succ]
        linarith
    exact (aux z hyz).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty (by omega : ¬ y < z), sum_empty]
    positivity

theorem repeatedSlotMass_le {S : Finset ℕ} {y z : ℕ} (hy : 0 < y)
    (hS : S ⊆ Ioc y z) : slotMass (S, 2) ≤ (y : ℝ)⁻¹ := by
  apply le_trans _ (inverse_square_Ioc_le (z := z) hy)
  unfold slotMass
  exact sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)

#print axioms finalPrimeProfileUnion_card_le
#print axioms repeatedSlotMass_le

end KiwiLean.P11a
