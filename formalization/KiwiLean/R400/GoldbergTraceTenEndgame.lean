import KiwiLean.R400.GoldbergAffineApproximation
import KiwiLean.R400.ResidueMoments

/-!
# R400 §4: the two trace-ten cases contradict the actual degree moments

The only coefficient estimates used here are the two exact linear
budgets and the common absolute Taylor tail. Given the residue moments
(8), the constructed constant or affine polynomial contradicts the
signed-mass imbalance. The proof does not establish those coefficient
budgets from a modular/strip approximation.
-/

open Complex Polynomial

namespace KiwiLean.R400

/-- The actual polynomial tests contradict the (3,1) and (2,3) signed
moment balances, given the exact Taylor bounds of (7). -/
theorem goldberg_trace_ten_false_of_taylor_bounds_and_moments
    {L : ℂ → ℂ} {R B : ℝ} (radius : 1 < R) (analytic : AnalyticOnNhd ℂ L (Metric.closedBall 0 R))
    (marks : Finset ℂ) (zeros ones : ℂ → ℕ)
    (exclusive : ∀ a ∈ marks, zeros a = 0 ∨ ones a = 0)
    (inside : ∀ a ∈ marks, ‖a‖ ≤ 1)
    (t : ℕ)
    (caseData :
      (t = 1 ∧ (∑ a ∈ marks, zeros a) = 3 ∧ (∑ a ∈ marks, ones a) = 1 ∧
        ‖goldbergTaylorCoeff L 1‖ < 21 / 100) ∨
      (t = 2 ∧ (∑ a ∈ marks, zeros a) = 2 ∧ (∑ a ∈ marks, ones a) = 3 ∧
        ‖goldbergTaylorCoeff L 1‖ ≤ 27 / 50))
    (tail : HasSum (fun n : ℕ => ‖goldbergTaylorCoeff L (n + 2)‖) B)
    (tailSmall : B < 1 / 40)
    (moments : ∀ T : ℂ[X], T.degree < (t : WithBot ℕ) →
      ∑ a ∈ marks, signedMarkWeight zeros ones a * Complex.exp (-L a) * T.eval a = 0) :
    False := by
  have contradictWith {T : ℂ[X]} (degree : T.degree < (t : WithBot ℕ)) (error : ℝ)
      (balances :
        ((∑ a ∈ marks, zeros a) = 3 ∧ (∑ a ∈ marks, ones a) = 1 ∧ error = 1 / 2) ∨
        ((∑ a ∈ marks, zeros a) = 2 ∧ (∑ a ∈ marks, ones a) = 3 ∧ error = 1 / 5))
      (near : ∀ a ∈ marks, ‖T.eval a * Complex.exp (-L a) - 1‖ < error) : False := by
    apply trace_ten_weighted_moment_impossible marks zeros ones exclusive
      (fun a => T.eval a * Complex.exp (-L a)) error balances _ near
    calc
      _ = ∑ a ∈ marks, signedMarkWeight zeros ones a * Complex.exp (-L a) * T.eval a := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = 0 := moments T degree
  rcases caseData with ⟨order, zeroSum, oneSum, first⟩ | ⟨order, zeroSum, oneSum, first⟩
  · have constantDegree : (C (Complex.exp (L 0))).degree < (t : WithBot ℕ) := by
      rw [order]
      exact degree_C_le.trans_lt (by norm_num)
    exact contradictWith constantDegree (1 / 2) (.inl ⟨zeroSum, oneSum, rfl⟩)
      (fun a marked => goldberg_constant_test_error_lt_half radius analytic first tail tailSmall
        (inside a marked))
  · obtain ⟨T, smallDegree, near⟩ :=
      exists_goldberg_affine_test_error_lt_fifth radius analytic first tail tailSmall
    have affineDegree : T.degree < (t : WithBot ℕ) := by simpa [order] using smallDegree
    exact contradictWith affineDegree (1 / 5) (.inr ⟨zeroSum, oneSum, rfl⟩)
      (fun a marked => near a (inside a marked))

end KiwiLean.R400
