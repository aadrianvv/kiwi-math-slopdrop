import KiwiLean.R400.GoldbergActualMarking
import KiwiLean.R400.GlobalWordReductionFromAnnulus

/-!
# R400 §1: the actual original f into the conditional annulus dispatcher

Rescale the original disk of radius 39 to the unit disk. The two
middle circles agree pointwise after that same rescaling. The freely
marked word and its positive unequal exponents come from the actual
holomorphic map and its analytic multiplicities. The only analytic
radius estimate still explicit here is the distinct trace-14 bound.
-/

set_option autoImplicit false

namespace KiwiLean.R400.GoldbergOriginalAnnulusDispatch

open Set Metric unitInterval
open BEAnnulus LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy
open GoldbergPullback GoldbergMarkedFactorization GoldbergConnectedTraceTen
open GoldbergActualMarking GoldbergMarkingOrientation
noncomputable section

/-- The literal original-to-unit rescaling: the original marked unit
disk becomes the closed disk of radius 1/39. -/
def rescaleOriginalToUnit (f : ℂ → ℂ) (z : ℂ) : ℂ := f ((39 : ℂ) * z)

private theorem norm_rescale (z : ℂ) : ‖(39 : ℂ) * z‖ = 39 * ‖z‖ := by
  rw [norm_mul, Complex.norm_ofNat]

theorem rescaleOriginal_analytic_unitAnnulus (f : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ f (ball 0 39)) :
    AnalyticOnNhd ℂ (rescaleOriginalToUnit f) (unitAnnulus (1 / 39)) := by
  intro z inz
  have inside : (39 : ℂ) * z ∈ ball (0 : ℂ) 39 := by
    rw [Metric.mem_ball, dist_zero_right, norm_rescale]
    linarith [inz.2]
  exact (analytic _ inside).comp (analyticAt_const.mul analyticAt_id)

theorem rescaleOriginal_omits_unitAnnulus (f : ℂ → ℂ) (omits : OmitsOnAnnulus f) :
    ∀ z ∈ unitAnnulus (1 / 39), rescaleOriginalToUnit f z ≠ 0 ∧ rescaleOriginalToUnit f z ≠ 1 := by
  intro z hz
  apply omits ((39 : ℂ) * z)
  · rw [norm_rescale]
    linarith [hz.1]
  · rw [norm_rescale]
    linarith [hz.2]

/-- The two literal middle-circle parametrizations agree under
rescaling, for every time in the original positive turn. -/
theorem rescaleOriginal_middleCircle (f : ℂ → ℂ) (u : I) :
    rescaleOriginalToUnit f ((Real.sqrt (1 / 39 : ℝ) : ℂ) * positiveTurn u) =
      f ((goldbergCenterRadius : ℂ) * positiveTurn u) := by
  have radius : (39 : ℝ) * Real.sqrt (1 / 39 : ℝ) = Real.sqrt 39 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, ← mul_div_assoc, mul_one]
    exact (div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 39))).2
      (by simpa only [pow_two] using (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 39)).symm)
  have radiusC : (39 : ℂ) * (Real.sqrt (1 / 39 : ℝ) : ℂ) = (goldbergCenterRadius : ℂ) := by
    unfold goldbergCenterRadius
    exact_mod_cast radius
  rw [rescaleOriginalToUnit, ← mul_assoc, radiusC]

private theorem zero_multiplicity_positive {f : ℂ → ℂ} {U : Set ℂ}
    (analytic : AnalyticOnNhd ℂ f U) (preconnected : IsPreconnected U)
    {x z : ℂ} (start : x ∈ U) (startNonzero : f x ≠ 0) (inside : z ∈ U) (isZero : f z = 0) :
    0 < goldbergZeroMultiplicity f z := by
  have startOrder : analyticOrderAt f x = 0 :=
    (analytic x start).analyticOrderAt_eq_zero.mpr startNonzero
  have finite : analyticOrderAt f z ≠ ⊤ :=
    analytic.analyticOrderAt_ne_top_of_isPreconnected preconnected start inside
      (by rw [startOrder]; simp)
  obtain ⟨order, orderEq⟩ := ENat.ne_top_iff_exists.mp finite
  have orderPos : 0 < order := by
    by_contra! notPos
    have orderZero := Nat.eq_zero_of_le_zero notPos
    have analyticZero : analyticOrderAt f z = 0 := by rw [← orderEq, orderZero]; rfl
    exact ((analytic z inside).analyticOrderAt_eq_zero.mp analyticZero) isZero
  simpa [goldbergZeroMultiplicity, isZero, analyticOrderNatAt, ← orderEq] using orderPos

/-- The number of distinct marked points is at most the sum of their
two total analytic multiplicities, for the actual original disk.
This is only the elementary finite-count comparison, not Dubinin. -/
theorem original_mark_card_le_total_multiplicity (f : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ f (ball 0 39)) (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1) :
    marks.card ≤ (∑ a ∈ marks, goldbergZeroMultiplicity f a) +
      (∑ a ∈ marks, goldbergOneMultiplicity f a) := by
  have referenceIn : (2 : ℂ) ∈ ball (0 : ℂ) 39 := by
    rw [mem_ball, dist_zero_right, Complex.norm_ofNat]
    norm_num
  have omitted := omits_of_exact_unit_marks f marks marksExactly unitMarks 2
    (by rw [Complex.norm_ofNat]; norm_num) (by rw [Complex.norm_ofNat]; norm_num)
  have convex : IsPreconnected (ball (0 : ℂ) 39) := (convex_ball (0 : ℂ) 39).isPreconnected
  have each (a : ℂ) (atMark : a ∈ marks) :
      1 ≤ goldbergZeroMultiplicity f a + goldbergOneMultiplicity f a := by
    obtain ⟨inDisk, zero | one⟩ := (marksExactly a).mp atMark
    · have zeroPositive := zero_multiplicity_positive analytic convex referenceIn omitted.1 inDisk zero
      omega
    · have complementNonzero : orientedFunction true f 2 ≠ 0 := by
        change 1 - f 2 ≠ 0
        exact sub_ne_zero.mpr omitted.2.symm
      have complementZero : orientedFunction true f a = 0 := by
        change 1 - f a = 0
        rw [one, sub_self]
      have onePositive := zero_multiplicity_positive (orientedFunction_analytic true analytic)
        convex referenceIn complementNonzero inDisk complementZero
      have swapped : goldbergZeroMultiplicity (orientedFunction true f) a =
          goldbergOneMultiplicity f a := orientedFunction_zeroMultiplicity true f a
      rw [swapped] at onePositive
      omega
  calc
    marks.card = ∑ _a ∈ marks, (1 : ℕ) := by simp
    _ ≤ ∑ a ∈ marks, (goldbergZeroMultiplicity f a + goldbergOneMultiplicity f a) :=
      Finset.sum_le_sum each
    _ = _ := Finset.sum_add_distrib

/-- The exact surviving words for the actual original map, retaining
only the improved trace-14 estimate as an analytic radius input.
The positive unequal assumptions are on the original analytic
multiplicities, not on a guessed word. -/
theorem original_map_marked_annulus_dispatch
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball 0 39)) (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1)
    (zeroPositive : 0 < ∑ a ∈ marks, goldbergZeroMultiplicity f a)
    (onePositive : 0 < ∑ a ∈ marks, goldbergOneMultiplicity f a)
    (different : (∑ a ∈ marks, goldbergZeroMultiplicity f a) ≠
      (∑ a ∈ marks, goldbergOneMultiplicity f a))
    (improved :
      let N₀ := ∑ a ∈ marks, goldbergZeroMultiplicity f a
      let N₁ := ∑ a ∈ marks, goldbergOneMultiplicity f a
      (((N₀ = 4 ∧ N₁ = 1) ∨ (N₀ = 4 ∧ N₁ = 3)) ∨
        ((N₁ = 4 ∧ N₀ = 1) ∨ (N₁ = 4 ∧ N₀ = 3))) →
        traceFourteenImprovedRadius marks.card ≤ 1 / 39) :
    ∃ y : ℝ, ∃ hy : 1 ≤ y, ∃ word oriented : Word,
      (oriented = word ∨ oriented = switchWordValues word) ∧ GoldbergSurvivingWord oriented ∧
      CyclicallyReduced word ∧
      exponentA word = ((∑ a ∈ marks, goldbergZeroMultiplicity f a : ℕ) : ℤ) ∧
      exponentB word = ((∑ a ∈ marks, goldbergOneMultiplicity f a : ℕ) : ℤ) ∧
      Nonempty (ClosedLoopHomotopy (wordLoop y hy word)
        (originalImageLoop f analytic (omits_of_exact_unit_marks f marks marksExactly unitMarks))) := by
  let omits := omits_of_exact_unit_marks f marks marksExactly unitMarks
  obtain ⟨y, hy, word, reduced, zeroCount, oneCount, ⟨marking⟩⟩ :=
    original_has_reduced_marking_with_exact_counts f analytic marks marksExactly unitMarks
  have positiveA : 0 < exponentA word := by rw [zeroCount]; exact_mod_cast zeroPositive
  have positiveB : 0 < exponentB word := by rw [oneCount]; exact_mod_cast onePositive
  have differentWord : exponentA word ≠ exponentB word := by
    rw [zeroCount, oneCount]
    exact_mod_cast different
  have qPos : 0 < marks.card := by
    by_contra! notPos
    have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero notPos)
    simp [empty] at zeroPositive
  have countBound : marks.card ≤ (exponentA word + exponentB word).toNat := by
    rw [zeroCount, oneCount, ← Nat.cast_add, Int.toNat_natCast]
    exact original_mark_card_le_total_multiplicity f analytic marks marksExactly unitMarks
  have scaledFinish (u : I) :
      (marking.toContinuousMap (1, u) : ℂ) =
        rescaleOriginalToUnit f ((Real.sqrt (1 / 39 : ℝ) : ℂ) * positiveTurn u) := by
    calc
      _ = (originalImageLoop f analytic omits u : ℂ) :=
        congrArg Subtype.val (marking.apply_one u)
      _ = f ((goldbergCenterRadius : ℂ) * positiveTurn u) :=
        originalImageLoop_eq_positiveRadiusCircle f analytic omits u
      _ = _ := (rescaleOriginal_middleCircle f u).symm
  have improvedForWord :
      (((exponentA word = 4 ∧ exponentB word = 1) ∨
          (exponentA word = 4 ∧ exponentB word = 3)) ∨
        ((exponentB word = 4 ∧ exponentA word = 1) ∨
          (exponentB word = 4 ∧ exponentA word = 3))) →
        traceFourteenImprovedRadius marks.card ≤ 1 / 39 := by
    rw [zeroCount, oneCount]
    exact_mod_cast improved
  obtain ⟨oriented, orientation, surviving⟩ :=
    goldberg_surviving_word_from_annulus_marking word (ρ := 1 / 39) (by norm_num) le_rfl marks.card qPos
      reduced positiveA positiveB differentWord
      (rescaleOriginalToUnit f) (rescaleOriginal_analytic_unitAnnulus f analytic)
      (rescaleOriginal_omits_unitAnnulus f omits) y hy marking.toContinuousMap
      (fun u => marking.apply_zero u) scaledFinish (fun s => marking.prop s) countBound improvedForWord
  exact ⟨y, hy, word, oriented, orientation, surviving, reduced, zeroCount, oneCount, ⟨marking⟩⟩

end

end KiwiLean.R400.GoldbergOriginalAnnulusDispatch
