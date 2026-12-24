import KiwiLean.R400.RadialStarTrace14Exclusion
import KiwiLean.R400.GoldbergOriginalAnnulusDispatch

/-!
# R400 §1: eliminate the actual trace-fourteen rows at radius 1/39

The original argument first rescales the disk of radius 39 to the unit
disk. The middle circle of that rounded annulus is exactly the middle
circle of the unwrapped radial star, so their actual marked loops agree.
The ordinary annulus bound and the finite census identify trace 14;
the new strict star-energy contradiction eliminates it. This does not
assert the variable-radius improved estimate for general marked maps.
-/

set_option autoImplicit false

namespace KiwiLean.R400.RadialStarOriginalDispatch

open Set Metric unitInterval
open BEAnnulus LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy
open GoldbergPullback GoldbergMarkedFactorization GoldbergConnectedTraceTen GoldbergActualMarking
open GoldbergOriginalAnnulusDispatch
open RadialStarDomain RadialStarLift RadialStarEnergy RadialStarTraceFourteen

noncomputable section

/-- The two ordered rows with first count four both have absolute trace fourteen. -/
private theorem census_trace_fourteen (word : Word) (reduced : CyclicallyReduced word)
    (positiveB : 0 < exponentB word) (largerA : exponentB word < exponentA word)
    (short : word.length ≤ 7) (traceBound : (wordMatrix word).trace.natAbs ≤ 14)
    (four : exponentA word = 4) :
    (wordMatrix word).trace.natAbs = 14 := by
  obtain ⟨i, _, row⟩ := classifyCyclicWords word short reduced positiveB largerA traceBound
  let firstFour := fun entry : Word × ℤ => decide (exponentA entry.1 = 4)
  have matchingRow : (rotate word i, (wordMatrix word).trace) ∈ traceTable.filter firstFour := by
    apply List.mem_filter.mpr
    exact ⟨row, by simp [firstFour, exponentA_rotate, four]⟩
  have census : (traceTable.filter firstFour).map (fun entry => entry.2.natAbs) =
      [14, 14] := by decide
  have listed : (wordMatrix word).trace.natAbs ∈
      (traceTable.filter firstFour).map (fun entry => entry.2.natAbs) :=
    List.mem_map.mpr ⟨_, matchingRow, rfl⟩
  rw [census] at listed
  simpa using listed

private theorem word_length_at_least_two (word : Word) (positiveA : 0 < exponentA word)
    (positiveB : 0 < exponentB word) : 2 ≤ word.length := by
  cases word with
  | nil => simp [exponentA] at positiveA
  | cons first tail =>
    cases tail with
    | nil => cases first <;> simp [exponentA, exponentB] at positiveA positiveB
    | cons next rest => simp

private theorem middle_coordinate (hL : 0 < Real.log 39) (marks : Finset ℂ) (u : I) :
    coordinate (Real.log 39) (middleTurn hL marks u) =
      (Real.sqrt (1 / 39 : ℝ) : ℂ) * positiveTurn u := by
  change Complex.exp (((Real.log 39 / 2 : ℝ) : ℂ) + turn * ((u : ℝ) : ℂ) -
      (Real.log 39 : ℂ)) = _
  have regroup : (((Real.log 39 / 2 : ℝ) : ℂ) + turn * ((u : ℝ) : ℂ) -
      (Real.log 39 : ℂ)) = (((-Real.log 39) / 2 : ℝ) : ℂ) + turn * ((u : ℝ) : ℂ) := by
    push_cast
    ring
  rw [regroup, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_half, mark_radius_literal]
  rfl

private theorem exists_nonzero_mark (f : ℂ → ℂ) (marks : Finset ℂ)
    (positiveZero : 0 < ∑ p ∈ marks, goldbergZeroMultiplicity f p)
    (positiveOne : 0 < ∑ p ∈ marks, goldbergOneMultiplicity f p) :
    ∃ p ∈ marks, p ≠ (0 : ℂ) := by
  have zeroHere : ∃ p ∈ marks, f p = 0 := by
    by_contra! missing
    have nomarks : (∑ p ∈ marks, goldbergZeroMultiplicity f p) = 0 := by
      exact Finset.sum_eq_zero fun p present => by
        simp [goldbergZeroMultiplicity, missing p present]
    omega
  have oneHere : ∃ p ∈ marks, f p = 1 := by
    by_contra! missing
    have nomarks : (∑ p ∈ marks, goldbergOneMultiplicity f p) = 0 := by
      exact Finset.sum_eq_zero fun p present => by
        simp [goldbergOneMultiplicity, missing p present]
    omega
  obtain ⟨p, pPresent, zero⟩ := zeroHere
  obtain ⟨q, qPresent, one⟩ := oneHere
  by_cases hp : p = 0
  · refine ⟨q, qPresent, ?_⟩
    intro hq
    have eq : f p = f q := congrArg f (hp.trans hq.symm)
    rw [zero, one] at eq
    exact zero_ne_one eq
  · exact ⟨p, pPresent, hp⟩

/-- Both absolute-trace-fourteen count pairs, in either value orientation,
are impossible for the actual original f. No improved radius input remains. -/
theorem original_trace_fourteen_counts_impossible (f : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ f (ball 0 39)) (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1)
    (counts :
      let N₀ := ∑ a ∈ marks, goldbergZeroMultiplicity f a
      let N₁ := ∑ a ∈ marks, goldbergOneMultiplicity f a
      (((N₀ = 4 ∧ N₁ = 1) ∨ (N₀ = 4 ∧ N₁ = 3)) ∨
        ((N₁ = 4 ∧ N₀ = 1) ∨ (N₁ = 4 ∧ N₀ = 3)))) : False := by
  classical
  let N₀ := ∑ a ∈ marks, goldbergZeroMultiplicity f a
  let N₁ := ∑ a ∈ marks, goldbergOneMultiplicity f a
  change (((N₀ = 4 ∧ N₁ = 1) ∨ (N₀ = 4 ∧ N₁ = 3)) ∨
    ((N₁ = 4 ∧ N₀ = 1) ∨ (N₁ = 4 ∧ N₀ = 3))) at counts
  have positiveZero : 0 < N₀ := by omega
  have positiveOne : 0 < N₁ := by omega
  have different : N₀ ≠ N₁ := by omega
  have finiteCount : N₀ + N₁ ≤ 7 := by omega
  have markCount := (original_mark_card_le_total_multiplicity
    f analytic marks marksExactly unitMarks).trans finiteCount

  let omits := omits_of_exact_unit_marks f marks marksExactly unitMarks
  obtain ⟨y, hy, word, reduced, zeroCount, oneCount, ⟨marking⟩⟩ :=
    original_has_reduced_marking_with_exact_counts f analytic marks marksExactly unitMarks
  change exponentA word = (N₀ : ℤ) at zeroCount
  change exponentB word = (N₁ : ℤ) at oneCount
  have positiveA : 0 < exponentA word := by omega
  have positiveB : 0 < exponentB word := by omega
  have distinctAB : exponentA word ≠ exponentB word := by omega
  have length := trace_length_bound_of_positive_unequal_word word reduced positiveA positiveB distinctAB
  have two := word_length_at_least_two word positiveA positiveB
  have hyperbolic : 2 < (wordMatrix word).trace.natAbs := by omega

  let g := rescaleOriginalToUnit f
  have scaledFinish (u : I) :
      (marking.toContinuousMap (1, u) : ℂ) =
        g ((Real.sqrt (1 / 39 : ℝ) : ℂ) * positiveTurn u) := by
    calc
      _ = (originalImageLoop f analytic omits u : ℂ) := congrArg Subtype.val (marking.apply_one u)
      _ = f ((goldbergCenterRadius : ℂ) * positiveTurn u) :=
        originalImageLoop_eq_positiveRadiusCircle f analytic omits u
      _ = _ := (rescaleOriginal_middleCircle f u).symm
  have rhoPos : 0 < (1 / 39 : ℝ) := by norm_num
  have rhoSmall : (1 / 39 : ℝ) < 1 := by norm_num
  have annulusAnalytic := rescaleOriginal_analytic_unitAnnulus f analytic
  have annulusOmits := rescaleOriginal_omits_unitAnnulus f omits
  have annular := traceBEAnnularRadius_le_of_annulus_free_marking rhoPos rhoSmall word hyperbolic
    g annulusAnalytic annulusOmits y hy marking.toContinuousMap marking.apply_zero
    (fun u => Subtype.ext ((scaledFinish u).trans
      (annulus_center_image_loop rhoPos rhoSmall g annulusAnalytic annulusOmits u).symm)) marking.prop
  have traceBound := wordMatrix_traceMagnitude_le_fourteen
    (traceMagnitude_lt_eighteen_of_annular_estimate le_rfl annular)
  have short : word.length ≤ 7 := by omega
  have traceFourteen : (wordMatrix word).trace.natAbs = 14 := by
    by_cases orientation : exponentB word < exponentA word
    · exact census_trace_fourteen word reduced positiveB orientation short traceBound (by omega)
    · have switchedBound : (wordMatrix (switchWordValues word)).trace.natAbs ≤ 14 := by
        simpa only [trace_switchValues] using traceBound
      have switchedShort : (switchWordValues word).length ≤ 7 := by
        simpa [switchWordValues] using short
      have switchedPos : 0 < exponentB (switchWordValues word) := by
        simpa only [exponentB_switchValues] using positiveA
      have switchedOrder : exponentB (switchWordValues word) < exponentA (switchWordValues word) := by
        rw [exponentB_switchValues, exponentA_switchValues]
        omega
      have switchedFour : exponentA (switchWordValues word) = 4 := by
        rw [exponentA_switchValues]
        omega
      simpa only [trace_switchValues] using
        census_trace_fourteen (switchWordValues word) (cyclicallyReduced_switchValues reduced)
          switchedPos switchedOrder switchedShort switchedBound switchedFour

  let scaled := marks.image fun z : ℂ => z / 39
  have scaledCount : scaled.card ≤ 7 := Finset.card_image_le.trans markCount
  have scaledNonzero : ∃ p ∈ scaled, p ≠ (0 : ℂ) := by
    obtain ⟨p, present, nonzero⟩ := exists_nonzero_mark f marks positiveZero positiveOne
    exact ⟨p / 39, Finset.mem_image.mpr ⟨p, present, rfl⟩,
      div_ne_zero nonzero (by norm_num)⟩
  have scaledSmall : ∀ p ∈ scaled, ‖p‖ ≤ Real.exp (-Real.log 39) := by
    intro p present
    obtain ⟨a, atMark, rfl⟩ := Finset.mem_image.mp present
    rw [norm_div, Complex.norm_ofNat, mark_radius_literal, div_le_div_iff_of_pos_right (by norm_num)]
    exact unitMarks a atMark
  have inOriginal (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (39 : ℂ) * z ∈ ball (0 : ℂ) 39 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_ofNat]
    rw [Metric.mem_ball, dist_zero_right] at hz
    linarith
  have scaledAnalytic : AnalyticOnNhd ℂ g (ball 0 1) := by
    intro z hz
    exact (analytic _ (inOriginal z hz)).comp (analyticAt_const.mul analyticAt_id)
  have scaledComplete : ∀ z ∈ ball (0 : ℂ) 1, g z = 0 ∨ g z = 1 → z ∈ scaled := by
    intro z hz hits
    refine Finset.mem_image.mpr ⟨(39 : ℂ) * z, (marksExactly _).mpr ⟨inOriginal z hz, hits⟩, ?_⟩
    ring
  have hL : 0 < Real.log 39 := (by norm_num : (0 : ℝ) < 183 / 50).trans log_thirtyNine_lower
  have starFinish (u : I) : marking.toContinuousMap (1, u) =
      imageLoop hL (pullback scaledSmall g scaledAnalytic scaledComplete)
        (pullback_shift scaledSmall g scaledAnalytic scaledComplete) u := by
    apply Subtype.ext
    change (marking.toContinuousMap (1, u) : ℂ) = g (coordinate (Real.log 39) (middleTurn hL scaled u))
    rw [middle_coordinate]
    exact scaledFinish u
  exact trace14_excluded_of_free_marking scaledCount scaledNonzero scaledSmall word traceFourteen g
    scaledAnalytic scaledComplete y hy marking.toContinuousMap marking.apply_zero starFinish marking.prop

/-- Actual original annulus dispatcher, with no Dubinin or improved trace-14
estimate premise. The surviving trace-ten and fixed-count branches are left intact. -/
theorem original_map_marked_annulus_dispatch_without_Dubinin
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball 0 39)) (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1)
    (zeroPositive : 0 < ∑ a ∈ marks, goldbergZeroMultiplicity f a)
    (onePositive : 0 < ∑ a ∈ marks, goldbergOneMultiplicity f a)
    (different : (∑ a ∈ marks, goldbergZeroMultiplicity f a) ≠
      (∑ a ∈ marks, goldbergOneMultiplicity f a)) :
    ∃ y : ℝ, ∃ hy : 1 ≤ y, ∃ word oriented : Word,
      (oriented = word ∨ oriented = switchWordValues word) ∧ GoldbergSurvivingWord oriented ∧
      CyclicallyReduced word ∧
      exponentA word = ((∑ a ∈ marks, goldbergZeroMultiplicity f a : ℕ) : ℤ) ∧
      exponentB word = ((∑ a ∈ marks, goldbergOneMultiplicity f a : ℕ) : ℤ) ∧
      Nonempty (ClosedLoopHomotopy (wordLoop y hy word)
        (originalImageLoop f analytic (omits_of_exact_unit_marks f marks marksExactly unitMarks))) := by
  exact original_map_marked_annulus_dispatch f analytic marks marksExactly unitMarks
    zeroPositive onePositive different
    (fun counts => (original_trace_fourteen_counts_impossible f analytic marks marksExactly unitMarks counts).elim)

end

end KiwiLean.R400.RadialStarOriginalDispatch
