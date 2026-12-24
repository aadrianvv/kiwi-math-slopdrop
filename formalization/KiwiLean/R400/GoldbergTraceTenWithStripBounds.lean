import KiwiLean.R400.GoldbergKernelModesAndMoments
import KiwiLean.R400.GoldbergTraceTenEndgame

/-!
# R400 §4: exclude both trace-ten configurations under the stated strip data

This connects the actual marked holomorphic function directly to the
trace-ten contradiction. The earlier analytic inputs remain explicit:
an actual continuous periodic corrected logarithm, its exact
exponential identity, and the two numerical coefficient estimates (7).
No statement about the existence of this log and estimates for the
modular model, the other trace cases, or a sharp upper construction is made.
-/

open Complex Metric Polynomial

namespace KiwiLean.R400

/-- On the zero fiber count the analytic multiplicity of f. -/
noncomputable def goldbergZeroMultiplicity (f : ℂ → ℂ) (a : ℂ) : ℕ := by
  classical
  exact if f a = 0 then analyticOrderNatAt f a else 0

/-- On the one fiber count the analytic multiplicity of f−1. -/
noncomputable def goldbergOneMultiplicity (f : ℂ → ℂ) (a : ℂ) : ℕ := by
  classical
  exact if f a = 1 then analyticOrderNatAt (fun z => f z - 1) a else 0

private theorem exists_mark_of_nonzero_sum {marks : Finset ℂ} {m : ℂ → ℕ}
    (sumNonzero : (∑ a ∈ marks, m a) ≠ 0) : ∃ a ∈ marks, m a ≠ 0 := by
  by_contra! noMark
  exact sumNonzero (Finset.sum_eq_zero noMark)

/-- The §4 exclusion of the two trace-ten cases in the exact scaled
circle model, conditional on the actual corrected strip data and (7).
The marked counts are the analytic multiplicities of f itself. -/
theorem goldberg_trace_ten_excluded_with_corrected_log_bounds
    {f correctedLog : ℂ → ℂ} {radius outer B : ℝ}
    (radiusAboveOne : 1 < radius) (outerRadius : radius < outer)
    (analytic : AnalyticOnNhd ℂ f (closedBall 0 outer))
    (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ closedBall (0 : ℂ) outer ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1)
    (t : ℕ)
    (correctedContinuous : Continuous (fun θ : ℝ => correctedLog ((θ : ℂ) * I)))
    (correctedCloses : correctedLog (((2 * Real.pi : ℝ) : ℂ) * I) = correctedLog 0)
    (correctedExp : ∀ θ : ℝ, Complex.exp (correctedLog ((θ : ℂ) * I)) =
      Complex.exp ((t : ℂ) * ((θ : ℂ) * I)) *
        (circleMap 0 radius θ * goldbergKernel f (circleMap 0 radius θ)))
    (caseData :
      (t = 1 ∧ (∑ a ∈ marks, goldbergZeroMultiplicity f a) = 3 ∧
        (∑ a ∈ marks, goldbergOneMultiplicity f a) = 1 ∧
        ‖(radius : ℂ)⁻¹ * StripFourier.coefficient correctedLog 1‖ < 21 / 100) ∨
      (t = 2 ∧ (∑ a ∈ marks, goldbergZeroMultiplicity f a) = 2 ∧
        (∑ a ∈ marks, goldbergOneMultiplicity f a) = 3 ∧
        ‖(radius : ℂ)⁻¹ * StripFourier.coefficient correctedLog 1‖ ≤ 27 / 50))
    (fourierTail : HasSum (fun n : ℕ => ‖((radius : ℂ)⁻¹) ^ (n + 2) *
      StripFourier.coefficient correctedLog ((n + 2 : ℕ) : ℤ)‖) B)
    (tailSmall : B < 1 / 40) : False := by
  have radiusPositive := lt_trans zero_lt_one radiusAboveOne
  have marksInside (a : ℂ) (marked : a ∈ marks) : a ∈ ball 0 radius := by
    rw [mem_ball, dist_zero_right]
    exact (unitMarks a marked).trans_lt radiusAboveOne
  have nonzeroMasses :
      (∑ a ∈ marks, goldbergZeroMultiplicity f a) ≠ 0 ∧
      (∑ a ∈ marks, goldbergOneMultiplicity f a) ≠ 0 := by
    rcases caseData with ⟨_, zeroMass, oneMass, _⟩ | ⟨_, zeroMass, oneMass, _⟩ <;>
      simp [zeroMass, oneMass]
  obtain ⟨a, aMark, aMass⟩ := exists_mark_of_nonzero_sum nonzeroMasses.1
  obtain ⟨b, bMark, bMass⟩ := exists_mark_of_nonzero_sum nonzeroMasses.2
  have aZero : f a = 0 := by
    by_contra notZero
    exact aMass (by simp [goldbergZeroMultiplicity, notZero])
  have bOne : f b = 1 := by
    by_contra notOne
    exact bMass (by simp [goldbergOneMultiplicity, notOne])
  have nonconstant : ∃ x ∈ ball (0 : ℂ) radius, ∃ y ∈ ball (0 : ℂ) radius, f x ≠ f y :=
    ⟨a, marksInside a aMark, b, marksInside b bMark, by simp [aZero, bOne]⟩
  obtain ⟨r, radiusLt, _, L, analyticL, _N, _, _, _, modes, moments⟩ :=
    goldbergKernel_degree_taylor_and_residue_moments radiusPositive outerRadius analytic
      nonconstant marks marksExactly marksInside t correctedContinuous correctedCloses correctedExp
  have centralAnalytic : AnalyticOnNhd ℂ L (closedBall 0 radius) :=
    fun z zIn => analyticL z (mem_ball.mpr ((mem_closedBall.mp zIn).trans_lt radiusLt))
  have exclusive (z : ℂ) (_marked : z ∈ marks) :
      goldbergZeroMultiplicity f z = 0 ∨ goldbergOneMultiplicity f z = 0 := by
    by_cases hitsZero : f z = 0
    · exact .inr (by simp [goldbergOneMultiplicity, hitsZero])
    · exact .inl (by simp [goldbergZeroMultiplicity, hitsZero])
  have compareSigns (z : ℂ) (marked : z ∈ marks) :
      (goldbergSignedMultiplicity f z : ℂ) =
        signedMarkWeight (goldbergZeroMultiplicity f) (goldbergOneMultiplicity f) z := by
    rcases ((marksExactly z).1 marked).2 with zero | one
    · simp [goldbergSignedMultiplicity, goldbergZeroMultiplicity, goldbergOneMultiplicity,
        signedMarkWeight, zero]
    · simp [goldbergSignedMultiplicity, goldbergZeroMultiplicity, goldbergOneMultiplicity,
        signedMarkWeight, one]
  have firstMode : ‖goldbergTaylorCoeff L 1‖ =
      ‖(radius : ℂ)⁻¹ * StripFourier.coefficient correctedLog 1‖ := by
    simpa [goldbergTaylorCoeff] using congrArg norm (modes 1 zero_lt_one)
  have taylorTail : HasSum (fun n : ℕ => ‖goldbergTaylorCoeff L (n + 2)‖) B := by
    convert fourierTail using 1
    funext n
    exact congrArg norm (modes (n + 2) (by omega))
  apply goldberg_trace_ten_false_of_taylor_bounds_and_moments radiusAboveOne centralAnalytic
    marks (goldbergZeroMultiplicity f) (goldbergOneMultiplicity f) exclusive unitMarks t
    (by simpa only [firstMode] using caseData) taylorTail tailSmall
  intro test degree
  calc
    _ = ∑ a ∈ marks, (goldbergSignedMultiplicity f a : ℂ) * Complex.exp (-L a) * test.eval a := by
      apply Finset.sum_congr rfl
      intro z marked
      rw [compareSigns z marked]
    _ = 0 := moments test degree

end KiwiLean.R400
