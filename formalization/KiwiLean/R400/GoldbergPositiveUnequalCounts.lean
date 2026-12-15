import KiwiLean.R400.RadialStarOriginalDispatch
import KiwiLean.R400.GoldbergOrientedMarking

/-!
# R400: the only remaining positive unequal counts are 1 and 2

The certified word census gives a trace-six row and two trace-ten rows
after the analytic trace-fourteen exclusion. The trace-ten proof must
use the corresponding actual map f or 1 − f, and the actual rotated
free marking. It is not enough to replace a word by another one with
the same trace. This file's logical assembly allows separate audit of
the exact execution certificates that its final companion supplies.
-/

set_option autoImplicit false

namespace KiwiLean.R400.GoldbergPositiveUnequalCounts

open Set Metric unitInterval
open LambdaWordMonodromy GoldbergPullback GoldbergMarkedFactorization
open GoldbergConnectedTraceTen GoldbergMarkingOrientation RadialStarOriginalDispatch
open TraceTenChartConjugation IntervalReplay FourierCheck
noncomputable section

/-- Transfer a certified trace-ten row to the exact original analytic
function, after the prescribed value swap and cyclic rotation if needed. -/
private theorem trace_ten_row_impossible
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball 0 39)) (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1)
    (word oriented : Word) (y : ℝ) (hy : 1 ≤ y)
    (orientation : oriented = word ∨ oriented = switchWordValues word)
    (zeroCount : exponentA word = ((∑ a ∈ marks, goldbergZeroMultiplicity f a : ℕ) : ℤ))
    (oneCount : exponentB word = ((∑ a ∈ marks, goldbergOneMultiplicity f a : ℕ) : ℤ))
    (mark : ClosedLoopHomotopy (wordLoop y hy word)
      (originalImageLoop f analytic (omits_of_exact_unit_marks f marks marksExactly unitMarks)))
    (t : ℕ) {a b tr : ℤ} (row : GoldbergCyclicData oriented (chosenTraceTenWord t) a b tr)
    (cases : (t = 1 ∧ a = 3 ∧ b = 1) ∨ (t = 2 ∧ a = 2 ∧ b = 3))
    (lengthAccepted : checkLengthBracket = .ok true)
    {boxes : List Rectangle} (tableAccepted : checkFourierCase t = .ok boxes)
    {caseOutput : ℕ × ℕ} (caseAccepted : certifyMajorantCase t = .ok caseOutput) : False := by
  let avoids := omits_of_exact_unit_marks f marks marksExactly unitMarks
  obtain ⟨swap, wordEq, ⟨chosenMark⟩⟩ := original_free_marking_of_cyclic_data word oriented
    (chosenTraceTenWord t) orientation row f analytic avoids y hy mark
  let g := orientedFunction swap f
  let gAnalytic := orientedFunction_analytic swap analytic
  let gExact := orientedFunction_exact_marks swap marksExactly
  have gZero : exponentA oriented = ((∑ p ∈ marks, goldbergZeroMultiplicity g p : ℕ) : ℤ) := by
    rw [← wordEq]
    cases swap
    · simpa [orientedWord, g, orientedFunction_zeroMultiplicity] using zeroCount
    · simpa [orientedWord, g, exponentA_switchValues, orientedFunction_zeroMultiplicity] using oneCount
  have gOne : exponentB oriented = ((∑ p ∈ marks, goldbergOneMultiplicity g p : ℕ) : ℤ) := by
    rw [← wordEq]
    cases swap
    · simpa [orientedWord, g, orientedFunction_oneMultiplicity] using oneCount
    · simpa [orientedWord, g, exponentB_switchValues, orientedFunction_oneMultiplicity] using zeroCount
  have exactCountA : (∑ p ∈ marks, goldbergZeroMultiplicity g p) = a.toNat := by
    rw [← row.countA, gZero, Int.toNat_natCast]
  have exactCountB : (∑ p ∈ marks, goldbergOneMultiplicity g p) = b.toNat := by
    rw [← row.countB, gOne, Int.toNat_natCast]
  have caseCounts :
      (t = 1 ∧ (∑ p ∈ marks, goldbergZeroMultiplicity g p) = 3 ∧
        (∑ p ∈ marks, goldbergOneMultiplicity g p) = 1) ∨
      (t = 2 ∧ (∑ p ∈ marks, goldbergZeroMultiplicity g p) = 2 ∧
        (∑ p ∈ marks, goldbergOneMultiplicity g p) = 3) := by
    rw [exactCountA, exactCountB]
    rcases cases with ⟨ht, ha, hb⟩ | ⟨ht, ha, hb⟩
    · exact Or.inl ⟨ht, by norm_num [ha], by norm_num [hb]⟩
    · exact Or.inr ⟨ht, by norm_num [ha], by norm_num [hb]⟩
  exact goldberg_trace_ten_excluded_of_exact_marking g gAnalytic marks gExact unitMarks t caseCounts
    y hy chosenMark.toContinuousMap chosenMark.apply_zero chosenMark.apply_one chosenMark.prop
    lengthAccepted tableAccepted caseAccepted

/-- Exact classification relative only to the execution of the named
trace-ten arithmetic certificates. Those are supplied in the next file,
not analytic or geometric assumptions about the function or its marking. -/
theorem original_positive_unequal_counts_one_and_two_of_acceptances
    (lengthAccepted : checkLengthBracket = .ok true)
    (fourierAccepted : ∀ t : ℕ, t = 1 ∨ t = 2 → ∃ boxes, checkFourierCase t = .ok boxes)
    (majorantAccepted : ∀ t : ℕ, t = 1 ∨ t = 2 → ∃ output, certifyMajorantCase t = .ok output)
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball 0 39)) (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1)
    (zeroPositive : 0 < ∑ a ∈ marks, goldbergZeroMultiplicity f a)
    (onePositive : 0 < ∑ a ∈ marks, goldbergOneMultiplicity f a)
    (different : (∑ a ∈ marks, goldbergZeroMultiplicity f a) ≠
      (∑ a ∈ marks, goldbergOneMultiplicity f a)) :
    let N₀ := ∑ a ∈ marks, goldbergZeroMultiplicity f a
    let N₁ := ∑ a ∈ marks, goldbergOneMultiplicity f a
    (N₀ = 1 ∧ N₁ = 2) ∨ (N₀ = 2 ∧ N₁ = 1) := by
  obtain ⟨y, hy, word, oriented, orientation, surviving, _, zeroCount, oneCount, ⟨mark⟩⟩ :=
    original_map_marked_annulus_dispatch_without_Dubinin f analytic marks marksExactly
      unitMarks zeroPositive onePositive different
  rcases surviving with six | firstTen | secondTen
  · rcases orientation with same | swapped
    · have hA := six.countA
      have hB := six.countB
      rw [same, zeroCount] at hA
      rw [same, oneCount] at hB
      exact Or.inr ⟨by exact_mod_cast hA, by exact_mod_cast hB⟩
    · have hA := six.countA
      have hB := six.countB
      rw [swapped, exponentA_switchValues, oneCount] at hA
      rw [swapped, exponentB_switchValues, zeroCount] at hB
      exact Or.inl ⟨by exact_mod_cast hB, by exact_mod_cast hA⟩
  · obtain ⟨_, hf⟩ := fourierAccepted 1 (Or.inl rfl)
    obtain ⟨_, hm⟩ := majorantAccepted 1 (Or.inl rfl)
    exact False.elim (trace_ten_row_impossible f analytic marks marksExactly unitMarks word oriented y hy
      orientation zeroCount oneCount mark 1 firstTen (Or.inl ⟨rfl, rfl, rfl⟩)
      lengthAccepted hf hm)
  · obtain ⟨_, hf⟩ := fourierAccepted 2 (Or.inr rfl)
    obtain ⟨_, hm⟩ := majorantAccepted 2 (Or.inr rfl)
    exact False.elim (trace_ten_row_impossible f analytic marks marksExactly unitMarks word oriented y hy
      orientation zeroCount oneCount mark 2 secondTen (Or.inr ⟨rfl, rfl, rfl⟩)
      lengthAccepted hf hm)

end

end KiwiLean.R400.GoldbergPositiveUnequalCounts
