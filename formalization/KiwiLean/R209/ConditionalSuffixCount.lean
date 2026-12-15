import KiwiLean.R209.SmallOrderCounting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Ring

/-!
# R209: the exact conditional suffix count in §4.2

For one prefix witness, eligible suffix ranks are the unused ranks
greater than its last rank. Averaging over uniform permutations of the
unused ranks gives choose(a,h-j)/(h-j)!. The histogram theorem sums these
contributions and proves that the single denominator h! clears them.
No dynamic-program or running-time theorem is asserted.
-/

namespace KiwiLean.R209

open Equiv

section UniformOrder

variable {A : Type*} [Fintype A] [LinearOrder A]

/-- The h-subsets of the eligible ranks that are in increasing reference
order in a particular completion. -/
noncomputable def suffixWitnesses (reference completion : Perm A) (eligible : Finset A) (h : ℕ) :
    Finset (Finset A) := by
  classical
  exact (eligible.powersetCard h).filter (OrderAgreement reference completion)

/-- Use the same finite encoding of the completion space in all sums. -/
noncomputable def completionSample (A : Type*) [Fintype A] [LinearOrder A] :
    Finset (Perm A) := Finset.univ

/-- Total witness count over the uniform sample space of all completions. -/
noncomputable def totalSuffixWitnesses (reference : Perm A) (eligible : Finset A) (h : ℕ) : ℕ :=
  ∑ completion ∈ completionSample A, (suffixWitnesses reference completion eligible h).card

/-- Double-count an agreeing pair (completion, eligible tail subset). -/
theorem totalSuffixWitnesses_eq_fibre_sum (reference : Perm A) (eligible : Finset A) (h : ℕ) :
    totalSuffixWitnesses reference eligible h =
      ∑ t ∈ eligible.powersetCard h, (agreeingPermutations reference t).card := by
  classical
  calc
    totalSuffixWitnesses reference eligible h =
        ∑ completion ∈ completionSample A, ∑ t ∈ eligible.powersetCard h,
          if OrderAgreement reference completion t then 1 else 0 := by
      simp only [totalSuffixWitnesses, suffixWitnesses, Finset.card_filter]
    _ = ∑ t ∈ eligible.powersetCard h, ∑ completion ∈ completionSample A,
          if OrderAgreement reference completion t then 1 else 0 := Finset.sum_comm
    _ = _ := by simp only [agreeingPermutations, completionSample, Finset.card_filter]

/-- Each eligible tail subset has exactly a 1/h! share of the sample space.
Here the denominator is cleared as an identity of natural counts. -/
theorem totalSuffixWitnesses_mul_factorial (reference : Perm A) (eligible : Finset A) (h : ℕ) :
    totalSuffixWitnesses reference eligible h * h.factorial =
      eligible.card.choose h * (Fintype.card A).factorial := by
  classical
  rw [totalSuffixWitnesses_eq_fibre_sum, Finset.sum_mul]
  calc
    ∑ t ∈ eligible.powersetCard h, (agreeingPermutations reference t).card * h.factorial =
        ∑ _ ∈ eligible.powersetCard h, (Fintype.card A).factorial := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← (Finset.mem_powersetCard.1 ht).2, agreeingPermutations_card_mul]
    _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_powersetCard]

/-- Exact average of the number of eligible increasing h-tails. -/
theorem totalSuffixWitnesses_mean (reference : Perm A) (eligible : Finset A) (h : ℕ) :
    (totalSuffixWitnesses reference eligible h : ℚ) / ((Fintype.card A).factorial : ℚ) =
      (eligible.card.choose h : ℚ) / (h.factorial : ℚ) := by
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  exact_mod_cast totalSuffixWitnesses_mul_factorial reference eligible h

end UniformOrder

section Conditional

variable {A : Type*} [LinearOrder A]

/-- Bottom is the sentinel rank of the empty prefix. Otherwise only unused
ranks strictly above the last selected rank can extend this witness. -/
def suffixEligible (unused : Finset A) (last : WithBot A) : Finset unused :=
  Finset.univ.filter fun a => last < ((a : A) : WithBot A)

@[simp] theorem mem_suffixEligible (unused : Finset A) (last : WithBot A) (a : unused) :
    a ∈ suffixEligible unused last ↔ last < ((a : A) : WithBot A) := by
  simp [suffixEligible]

@[simp] theorem suffixEligible_empty_prefix (unused : Finset A) :
    suffixEligible unused ⊥ = Finset.univ := by
  ext a
  simp

/-- For j≤h, the actual tail extensions of a fixed length-j prefix witness in one
completion, represented as sets of h-j unused ranks in increasing order. -/
noncomputable def suffixExtensions (unused : Finset A) (last : WithBot A) (h j : ℕ)
    (completion : Perm unused) : Finset (Finset unused) :=
  suffixWitnesses (Equiv.refl unused) completion (suffixEligible unused last) (h - j)

/-- Uniform-completion mean for one prefix witness and one old order. -/
noncomputable def conditionalSuffixMean (unused : Finset A) (last : WithBot A) (h j : ℕ) : ℚ :=
  (totalSuffixWitnesses (Equiv.refl unused) (suffixEligible unused last) (h - j) : ℚ) /
    ((Fintype.card ↥unused).factorial : ℚ)

/-- The exact formula in §4.2: choose(a,h-j)/(h-j)!, with a the number of
unused ranks above the prefix's last rank. -/
theorem conditionalSuffixMean_eq_choose (unused : Finset A) (last : WithBot A) (h j : ℕ) :
    conditionalSuffixMean unused last h j =
      ((suffixEligible unused last).card.choose (h - j) : ℚ) / ((h - j).factorial : ℚ) :=
  totalSuffixWitnesses_mean (Equiv.refl unused) (suffixEligible unused last) (h - j)

theorem conditionalSuffixMean_eq_zero_of_not_enough (unused : Finset A) (last : WithBot A)
    (h j : ℕ) (notEnough : (suffixEligible unused last).card < h - j) :
    conditionalSuffixMean unused last h j = 0 := by
  rw [conditionalSuffixMean_eq_choose, Nat.choose_eq_zero_of_lt notEnough, Nat.cast_zero, zero_div]

/-- A prefix histogram is indexed by (witness length, last rank); the
multiplicity records the number of prefix witnesses at each state.
This is the uniform mean of all their extension counts. -/
noncomputable def conditionalHistogramMean (unused : Finset A) (h : ℕ)
    (states : Finset (ℕ × WithBot A)) (multiplicity : ℕ × WithBot A → ℕ) : ℚ :=
  ((∑ completion ∈ completionSample ↥unused, ∑ state ∈ states,
    multiplicity state * (suffixExtensions unused state.2 h state.1 completion).card : ℕ) : ℚ) /
    ((Fintype.card ↥unused).factorial : ℚ)

/-- Averaging over completions and summing the prefix histogram commute. -/
theorem conditionalHistogramMean_eq_sum (unused : Finset A) (h : ℕ)
    (states : Finset (ℕ × WithBot A)) (multiplicity : ℕ × WithBot A → ℕ) :
    conditionalHistogramMean unused h states multiplicity =
      ∑ state ∈ states, (multiplicity state : ℚ) * conditionalSuffixMean unused state.2 h state.1 := by
  classical
  unfold conditionalHistogramMean conditionalSuffixMean totalSuffixWitnesses suffixExtensions
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro state _
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The numerator with the common denominator h!. All operations here are
integer cardinalities, binomial coefficients and exact factorial division. -/
noncomputable def conditionalHistogramNumerator (unused : Finset A) (h : ℕ)
    (states : Finset (ℕ × WithBot A)) (multiplicity : ℕ × WithBot A → ℕ) : ℕ :=
  ∑ state ∈ states, multiplicity state * (suffixEligible unused state.2).card.choose (h - state.1) *
    (h.factorial / (h - state.1).factorial)

/-- Exactly the denominator-clearing step used by the conditional expectation
oracle. This is not a claim about the cost of computing the histogram. -/
theorem conditionalHistogramMean_mul_factorial (unused : Finset A) (h : ℕ)
    (states : Finset (ℕ × WithBot A)) (multiplicity : ℕ × WithBot A → ℕ) :
    (h.factorial : ℚ) * conditionalHistogramMean unused h states multiplicity =
      (conditionalHistogramNumerator unused h states multiplicity : ℚ) := by
  rw [conditionalHistogramMean_eq_sum, Finset.mul_sum, conditionalHistogramNumerator, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro state _
  have divides : (h - state.1).factorial ∣ h.factorial :=
    Nat.factorial_dvd_factorial (Nat.sub_le _ _)
  rw [conditionalSuffixMean_eq_choose, Nat.cast_mul, Nat.cast_mul, Nat.cast_div divides (by positivity)]
  ring

end Conditional

end KiwiLean.R209
