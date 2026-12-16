import KiwiLean.R400.WordTraceArithmetic
import KiwiLean.R400.TraceRadiusBounds

/-!
# R400 §1: from the actual small-radius estimate to the surviving words

The bounded kernel census already exists in WordCertificate. Here its
length and trace inputs are obtained from the actual annular bound,
the trace congruence, and the explicit historical length estimate.
The two trace-14 rows are then removed by the exact real comparison
for the improved estimate. The second trace-ten row is oriented as
B²ABA, with counts (2,3), just as in the analytic proof.
-/

namespace KiwiLean.R400

/-- A genuine cyclic representative, its exponent sums, and the
signed trace of the integer word lift. -/
structure GoldbergCyclicData (word representative : Word) (a b trace : ℤ) : Prop where
  rotation : ∃ i < word.length, rotate word i = representative
  countA : exponentA word = a
  countB : exponentB word = b
  signedTrace : (wordMatrix word).trace = trace

/-- Exactly the fixed-count companion and the two oriented analytic
trace-ten cases. The trace-six case is retained, not solved here. -/
def GoldbergSurvivingWord (word : Word) : Prop :=
  GoldbergCyclicData word [.A, .A, .B] 2 1 (-6) ∨
  GoldbergCyclicData word [.A, .A, .A, .B] 3 1 (-10) ∨
  GoldbergCyclicData word [.B, .B, .A, .B, .A] 2 3 10

/-- Start in the ordered-count orientation used by the existing census.
The external premises are the map's BE annulus estimate (2.4), the
actual word-length inequality from BE Theorem 3.1, and BE (1.5)/(1.6)
for the two trace-14 count pairs. -/
theorem goldberg_surviving_word_of_ordered_counts
    (word : Word) (ρ : ℝ) (q : ℕ) (positiveMarks : 0 < q)
    (small : ρ ≤ 1 / 39) (reduced : CyclicallyReduced word)
    (positiveB : 0 < exponentB word) (largerA : exponentB word < exponentA word)
    (annular : traceBEAnnularRadius (wordMatrix word).trace.natAbs ≤ ρ)
    (beWordLength : 2 * word.length ≤ (wordMatrix word).trace.natAbs)
    (markCount : q ≤ (exponentA word + exponentB word).toNat)
    (improved : ((exponentA word = 4 ∧ exponentB word = 1) ∨
        (exponentA word = 4 ∧ exponentB word = 3)) → traceFourteenImprovedRadius q ≤ ρ) :
    ∃ oriented : Word,
      (oriented = word ∨ oriented = switchWordValues word) ∧ GoldbergSurvivingWord oriented := by
  have traceLt := traceMagnitude_lt_eighteen_of_annular_estimate small annular
  have traceLe := wordMatrix_traceMagnitude_le_fourteen traceLt
  have wordShort : word.length ≤ 7 := by omega
  obtain ⟨i, iIn, row⟩ := classifyCyclicWords word wordShort reduced positiveB largerA traceLe
  have assemble {representative : Word} {trace a b : ℤ}
      (entry : (rotate word i, (wordMatrix word).trace) = (representative, trace))
      (countA : exponentA representative = a) (countB : exponentB representative = b) :
      GoldbergCyclicData word representative a b trace := by
    have rotation : rotate word i = representative := congrArg Prod.fst entry
    exact ⟨⟨i, iIn, rotation⟩,
      (exponentA_rotate word i).symm.trans (by rw [rotation, countA]),
      (exponentB_rotate word i).symm.trans (by rw [rotation, countB]),
      congrArg Prod.snd entry⟩
  simp only [traceTable, List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with six | firstTen | firstFourteen | secondTen | secondFourteen
  · exact ⟨word, .inl rfl, .inl (assemble six (by decide) (by decide))⟩
  · exact ⟨word, .inl rfl, .inr (.inl (assemble firstTen (by decide) (by decide)))⟩
  · have data := assemble firstFourteen (a := 4) (b := 1) (by decide) (by decide)
    have atMostSeven : q ≤ 7 := by
      rw [data.countA, data.countB] at markCount
      norm_num at markCount
      omega
    exact False.elim (not_lt_of_ge ((improved (.inl ⟨data.countA, data.countB⟩)).trans small)
      (traceFourteenImprovedRadius_gt_one_over_thirty_nine positiveMarks atMostSeven))
  · have data := assemble secondTen (a := 3) (b := 2) (by decide) (by decide)
    obtain ⟨j, jIn, rotation⟩ := data.rotation
    refine ⟨switchWordValues word, .inr rfl, .inr (.inr ⟨?_, ?_, ?_, ?_⟩)⟩
    · refine ⟨j, by simpa [switchWordValues] using jIn, ?_⟩
      rw [← switchWordValues_rotate, rotation]
      rfl
    · exact (exponentA_switchValues word).trans data.countB
    · exact (exponentB_switchValues word).trans data.countA
    · exact (trace_switchValues word).trans data.signedTrace
  · have data := assemble secondFourteen (a := 4) (b := 3) (by decide) (by decide)
    have atMostSeven : q ≤ 7 := by
      rw [data.countA, data.countB] at markCount
      norm_num at markCount
      exact markCount
    exact False.elim (not_lt_of_ge ((improved (.inr ⟨data.countA, data.countB⟩)).trans small)
      (traceFourteenImprovedRadius_gt_one_over_thirty_nine positiveMarks atMostSeven))

/-- Drop the initially ordered-count convention by using the genuine
generator swap, preserving the trace, length and total mark count.
The returned orientation is either the original word or its mark
interchange, with one of the three exact surviving cyclic forms. -/
theorem goldberg_surviving_word
    (word : Word) (ρ : ℝ) (q : ℕ) (positiveMarks : 0 < q)
    (small : ρ ≤ 1 / 39) (reduced : CyclicallyReduced word)
    (positiveA : 0 < exponentA word) (positiveB : 0 < exponentB word)
    (different : exponentA word ≠ exponentB word)
    (annular : traceBEAnnularRadius (wordMatrix word).trace.natAbs ≤ ρ)
    (beWordLength : 2 * word.length ≤ (wordMatrix word).trace.natAbs)
    (markCount : q ≤ (exponentA word + exponentB word).toNat)
    (improved : (((exponentA word = 4 ∧ exponentB word = 1) ∨
          (exponentA word = 4 ∧ exponentB word = 3)) ∨
        ((exponentB word = 4 ∧ exponentA word = 1) ∨
          (exponentB word = 4 ∧ exponentA word = 3))) → traceFourteenImprovedRadius q ≤ ρ) :
    ∃ oriented : Word,
      (oriented = word ∨ oriented = switchWordValues word) ∧ GoldbergSurvivingWord oriented := by
  by_cases largerA : exponentB word < exponentA word
  · exact goldberg_surviving_word_of_ordered_counts word ρ q positiveMarks small reduced positiveB
      largerA annular beWordLength markCount (fun counts => improved (.inl counts))
  · have largerB : exponentA word < exponentB word := lt_of_le_of_ne (le_of_not_gt largerA) different
    have switchedLength : (switchWordValues word).length = word.length := by
      simp [switchWordValues]
    obtain ⟨oriented, equality, outcome⟩ :=
      goldberg_surviving_word_of_ordered_counts (switchWordValues word) ρ q positiveMarks small
        (cyclicallyReduced_switchValues reduced)
        (by simpa only [exponentB_switchValues] using positiveA)
        (by simpa only [exponentA_switchValues, exponentB_switchValues] using largerB)
        (by simpa only [trace_switchValues] using annular)
        (by simpa only [trace_switchValues, switchedLength] using beWordLength)
        (by simpa only [exponentA_switchValues, exponentB_switchValues, add_comm] using markCount)
        (fun counts => improved (.inr (by
          simpa only [exponentA_switchValues, exponentB_switchValues] using counts)))
    refine ⟨oriented, ?_, outcome⟩
    rcases equality with same | switched
    · exact .inr same
    · exact .inl (switched.trans (switchWordValues_involutive word))

end KiwiLean.R400
