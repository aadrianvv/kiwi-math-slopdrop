import KiwiLean.R400.GoldbergKernelNodalCollar
import KiwiLean.R400.NodalLogPositiveModes
import KiwiLean.R400.ResidueMoments

/-!
# R400 §4: exact degree, Taylor modes, and residue moments for the kernel

The explicit analytic input is a continuous corrected logarithm on the
central circle, with equal endpoint values and the stated exponential
identity. It supplies circle nonvanishing and winding −t. From that and
the actual holomorphic f and marks, the theorem constructs the nodal
factorization, identifies the positive Taylor coefficients and proves
the residue moments (8). No numerical coefficient estimate or upper
extremal construction is assumed proved here.
-/

open Filter Set Complex Polynomial Metric
open scoped Topology BigOperators

namespace KiwiLean.R400

/-- Actual §4 consequences from the analytic corrected-log data. The
numerator is monic, the Fourier–Taylor transfer uses the inverse central
radius, and every residue moment of degree less than t vanishes. -/
theorem goldbergKernel_degree_taylor_and_residue_moments
    {f correctedLog : ℂ → ℂ} {radius outer : ℝ} (radiusPositive : 0 < radius)
    (outerRadius : radius < outer)
    (analytic : AnalyticOnNhd ℂ f (closedBall 0 outer))
    (nonconstant : ∃ x ∈ ball (0 : ℂ) radius, ∃ y ∈ ball (0 : ℂ) radius, f x ≠ f y)
    (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ closedBall (0 : ℂ) outer ∧ (f a = 0 ∨ f a = 1))
    (marksInside : ∀ a ∈ marks, a ∈ ball (0 : ℂ) radius)
    (t : ℕ) (correctedContinuous : Continuous (fun θ : ℝ => correctedLog ((θ : ℂ) * I)))
    (correctedCloses : correctedLog (((2 * Real.pi : ℝ) : ℂ) * I) = correctedLog 0)
    (correctedExp : ∀ θ : ℝ, Complex.exp (correctedLog ((θ : ℂ) * I)) =
      Complex.exp ((t : ℂ) * ((θ : ℂ) * I)) *
        (circleMap 0 radius θ * goldbergKernel f (circleMap 0 radius θ))) :
    ∃ r : ℝ, radius < r ∧ r < outer ∧
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball 0 r) ∧
    ∃ N : ℂ[X], N.Monic ∧ N.natDegree + t + 1 = marks.card ∧
    (∀ z ∈ sphere 0 radius, goldbergKernel f z =
      simplePoleNodalFactor (fun z => Complex.exp (L z)) N marks z) ∧
    (∀ n : ℕ, 0 < n → iteratedDeriv n L 0 / (n.factorial : ℂ) =
      ((radius : ℂ)⁻¹) ^ n * StripFourier.coefficient correctedLog (n : ℤ)) ∧
    ∀ test : ℂ[X], test.degree < (t : WithBot ℕ) →
      ∑ a ∈ marks, (goldbergSignedMultiplicity f a : ℂ) * Complex.exp (-L a) * test.eval a = 0 := by
  have noZeroOnCircle (z : ℂ) (onCircle : z ∈ sphere (0 : ℂ) radius) :
      goldbergKernel f z ≠ 0 := by
    have inRange : z ∈ Set.range (circleMap 0 radius) := by
      rwa [range_circleMap, abs_of_pos radiusPositive]
    obtain ⟨θ, rfl⟩ := inRange
    intro zero
    apply Complex.exp_ne_zero (correctedLog ((θ : ℂ) * I))
    rw [correctedExp θ, zero, mul_zero, mul_zero]
  obtain ⟨r, radiusLt, outerLt, finite, L, analyticL, data⟩ :=
    exists_goldbergKernel_log_nodal_on_collar radiusPositive outerRadius analytic nonconstant
      marks marksExactly marksInside noZeroOnCircle
  dsimp only at data
  obtain ⟨rootsInside, punctured, onCircle, residues⟩ := data
  let roots := positiveDivisorRoots finite.toFinset
    (MeromorphicOn.divisor (goldbergKernel f) (ball 0 r))
  let N : ℂ[X] := Lagrange.nodal roots Sigma.fst
  have analyticCentral : AnalyticOnNhd ℂ L (closedBall 0 radius) :=
    fun z zIn => analyticL z (mem_ball.mpr ((mem_closedBall.mp zIn).trans_lt radiusLt))
  have rootNorms : ∀ i ∈ roots, ‖i.1‖ < radius := by
    intro i copied
    simpa only [mem_ball, dist_zero_right] using rootsInside i copied
  have markNorms : ∀ a ∈ marks, ‖id a‖ < radius := by
    intro a marked
    simpa only [id_eq, mem_ball, dist_zero_right] using marksInside a marked
  have axialCont : Continuous (fun θ : ℝ => L (circleMap 0 radius θ)) := by
    apply continuous_iff_continuousAt.2
    intro θ
    exact (analyticCentral _ (circleMap_mem_closedBall 0 radiusPositive.le θ)).continuousAt.comp
      (continuous_circleMap 0 radius).continuousAt
  have angleFactorization (θ : ℝ) : goldbergKernel f (circleMap 0 radius θ) =
      Complex.exp (L (circleMap 0 radius θ)) * N.eval (circleMap 0 radius θ) /
        (Lagrange.nodal marks id).eval (circleMap 0 radius θ) := by
    simpa only [simplePoleNodalFactor] using
      onCircle _ (circleMap_mem_sphere 0 radiusPositive.le θ)
  let fullLog (θ : ℝ) := correctedLog ((θ : ℂ) * I) - (t : ℂ) * ((θ : ℂ) * I)
  have fullContinuous : Continuous fullLog := correctedContinuous.sub (by fun_prop)
  have fullExp (θ : ℝ) : Complex.exp (fullLog θ) =
      circleMap 0 radius θ * goldbergKernel f (circleMap 0 radius θ) := by
    change Complex.exp (correctedLog ((θ : ℂ) * I) - (t : ℂ) * ((θ : ℂ) * I)) = _
    rw [Complex.exp_sub, correctedExp]
    exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
  have fullIncrement : fullLog (2 * Real.pi) - fullLog 0 =
      ((-(t : ℤ) : ℤ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) := by
    simp only [fullLog, correctedCloses, ofReal_zero, zero_mul, mul_zero, sub_zero,
      Int.cast_neg, Int.cast_natCast]
    ring
  have circleNotation (θ : ℝ) : degreeCircle radius θ = circleMap 0 radius θ := by
    simp only [degreeCircle, circleMap_zero]
  have windingCount : (1 : ℤ) + (roots.card : ℤ) - (marks.card : ℤ) = -(t : ℤ) := by
    apply degree_balance_of_circle_log_factorization radiusPositive roots Sigma.fst marks id
      rootNorms markNorms (L := L) (M := goldbergKernel f) (circleLog := fullLog)
    · simpa only [circleNotation] using axialCont
    · exact fullContinuous
    · simpa only [circleNotation] using angleFactorization
    · simpa only [circleNotation] using fullExp
    · exact fullIncrement
  have degreeCount : N.natDegree + t + 1 = marks.card := by
    change (Lagrange.nodal roots Sigma.fst).natDegree + t + 1 = marks.card
    rw [Lagrange.natDegree_nodal]
    omega
  refine ⟨r, radiusLt, outerLt, L, analyticL, N, Lagrange.nodal_monic, degreeCount, onCircle, ?_, ?_⟩
  · intro n positiveMode
    apply taylorCoefficient_eq_inv_radius_pow_mul_strip radiusPositive
    apply angleCoefficient_of_corrected_nodal_log radiusPositive roots Sigma.fst marks id
      rootNorms markNorms (L := L) (M := goldbergKernel f) (-(t : ℤ)) analyticCentral
      correctedContinuous angleFactorization _ windingCount positiveMode
    simpa only [Int.cast_neg, Int.cast_natCast, neg_neg] using correctedExp
  · intro test degree
    have distinct : Set.InjOn (id : ℂ → ℂ) (marks : Set ℂ) := fun _ _ _ _ equal => equal
    apply goldberg_residue_moment marks id distinct N test degreeCount.le degree
    intro a marked
    have inDisk : a ∈ ball (0 : ℂ) r :=
      mem_ball.mpr ((mem_ball.mp (marksInside a marked)).trans radiusLt)
    exact rationalPoleWeight_eq_residue_mul_exp_neg marks id distinct N marked
      (analyticL a inDisk).continuousAt (punctured a inDisk)
      (goldbergSignedMultiplicity f a : ℂ) (residues a marked)

end KiwiLean.R400
