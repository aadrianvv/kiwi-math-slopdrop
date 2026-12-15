import KiwiLean.R400.GlobalWordReduction
import KiwiLean.R400.AlternatingWordDecomposition

/-!
# R400 §1: the reduction with no external word-length premise

The same exact annular and improved radius estimates still enter as
analytic data. The word length is now supplied from the actual cyclic
word using the alternating-block trace-potential proof, in the positive
unequal-count scope needed here.
-/

namespace KiwiLean.R400

/-- The oriented small-radius cases, deriving the length cutoff from
the actual cyclically reduced Γ(2) word. The external inputs left here
are analytic radius estimates, not any combinatorial classification
or trace-length bound. -/
theorem goldberg_surviving_word_from_radius_estimates
    (word : Word) (ρ : ℝ) (q : ℕ) (positiveMarks : 0 < q)
    (small : ρ ≤ 1 / 39) (reduced : CyclicallyReduced word)
    (positiveA : 0 < exponentA word) (positiveB : 0 < exponentB word)
    (different : exponentA word ≠ exponentB word)
    (annular : traceBEAnnularRadius (wordMatrix word).trace.natAbs ≤ ρ)
    (markCount : q ≤ (exponentA word + exponentB word).toNat)
    (improved : (((exponentA word = 4 ∧ exponentB word = 1) ∨
          (exponentA word = 4 ∧ exponentB word = 3)) ∨
        ((exponentB word = 4 ∧ exponentA word = 1) ∨
          (exponentB word = 4 ∧ exponentA word = 3))) → traceFourteenImprovedRadius q ≤ ρ) :
    ∃ oriented : Word,
      (oriented = word ∨ oriented = switchWordValues word) ∧ GoldbergSurvivingWord oriented :=
  goldberg_surviving_word word ρ q positiveMarks small reduced positiveA positiveB different annular
    (trace_length_bound_of_positive_unequal_word word reduced positiveA positiveB different)
    markCount improved

end KiwiLean.R400
