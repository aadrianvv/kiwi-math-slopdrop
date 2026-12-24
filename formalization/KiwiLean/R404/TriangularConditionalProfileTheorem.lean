import KiwiLean.R404.TriangularPositiveRecordGlue

/-! R404: all asserted conclusions from the checked reductions,
with the remaining spatial, shell, rectangle, cumulative and
positive-record suppliers listed as explicit hypotheses. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace KiwiLean.R404.Triangular

/-- This final supplier is the genuinely geometric / analytic
reservoir construction. The record atom and record mass are
ordinary probabilities under the actual coloring law. -/
def PositiveRecordInputs : Prop :=
  ∀ x : ℝ, ∃ (s a c : ℝ), 0 < s ∧ 0 < a ∧ 0 < c ∧
    ∀ᶠ R : ℝ in atTop,
      let l := ⌊R/s⌋₊
      let p := nearCriticalProbability x R
      let n := ⌊R^volumeExponent⌋₊
      ∃ (ι : Type) (S : Set Config) (Q : ReservoirPartition (siteLaw p) S clusterVolume ι) (I : Finset ι),
        a*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw p).real (Q.record i) ∧
        ∀ i ∈ I, siteLaw p (Q.record i) ≠ 0 ∧ Q.exteriorMass i ≤ n ∧
          c/(l:ℝ)^volumeExponent ≤ reservoirProductMass (Q.marginal i) (n-Q.exteriorMass i)

/-- The absolute normalized Eq. (1) is a relative equivalent on
compact scaling windows when the continuous profile is positive. -/
theorem compact_relative_leading_of_weighted {F : ℝ → ℝ} (hF : Continuous F)
    (hPos : ∀ x, 0 < F x)
    (uniform : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
      |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-F (cardinalityParameter n p)| ≤ ε)
    {I : Set ℝ} (hI : IsCompact I) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1, cardinalityParameter n p ∈ I →
      |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))/F (cardinalityParameter n p)-1| ≤ ε := by
  by_cases h : I.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hI.exists_isMinOn h hF.continuousOn
    filter_upwards [uniform (ε*F x) (mul_pos hε (hPos x))] with n hn p hp
    let y := cardinalityParameter n p
    have H : F x ≤ F y := hmin hp
    rw [← div_self (hPos y).ne',← sub_div,abs_div,abs_of_pos (hPos y)]
    exact (div_le_iff₀ (hPos y)).mpr ((hn p).trans (mul_le_mul_of_nonneg_left H hε.le))
  · exact Eventually.of_forall fun _ _ hp => False.elim (h ⟨_,hp⟩)

/-- R404's exact original ranked scope, *conditional* on the named
suppliers. In particular this does not assert that the remaining
near-critical geometry or positive-record probability has been proved. -/
theorem nearCritical_profile_of_checked_reductions
    (spatial : JointSpatialFourierInputs) (fourier : ReferenceFourierInputs)
    (rectangles : ReferenceRectangleInputs) {cV : ℝ} (critical : CriticalCumulativeLimit cV)
    (positiveRecords : PositiveRecordInputs) :
    ∃ F : ℕ → ℝ → ℝ, (∀ j, Continuous (F j)) ∧ (∀ x, 0 < F 0 x) ∧
      (∀ x ≠ 0, ContDiffAt ℝ ∞ (F 0) x) ∧ F 0 0 = sizeExponent*cV ∧
      (∀ j (H : ℝ), 0 ≤ H → ∃ B ≥ 0, ∀ x, |F j x| ≤ B*(1+|x|)^(-H)) ∧
      (∀ j (H : ℝ), 0 ≤ H → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |scaledCardinalityDiff j n p-F j (cardinalityParameter n p)| ≤ ε) ∧
      (∀ H : ℝ, 0 ≤ H → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-F 0 (cardinalityParameter n p)| ≤ ε) ∧
      (∀ I : Set ℝ, IsCompact I → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        cardinalityParameter n p ∈ I →
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))/F 0 (cardinalityParameter n p)-1| ≤ ε) ∧
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1 := by
  obtain ⟨F,hF,_,hSmooth,hCritical,hRapid,hWeighted,hLeading,hFormula⟩ :=
    nearCritical_weighted_normalized_profiles spatial fourier rectangles critical
  have window : CardinalityWindowLimit F := by
    intro j I hI ε hε
    filter_upwards [hWeighted j 0 le_rfl (ε/2) (half_pos hε)] with n hn p _
    have H := hn p
    rw [Real.rpow_zero,one_mul] at H
    exact H.trans_lt (half_lt_self hε)
  have hPos (x : ℝ) : 0 < F 0 x := by
    obtain ⟨s,a,c,hs,ha,hc,h⟩ := positiveRecords x
    exact parameterProfile_positive_of_fixedReservoirLowerBound
      (fixedReservoirLowerBound_of_positive_record_atoms hs ha hc h) window
  refine ⟨F,hF,hPos,hSmooth,hCritical,hRapid,hWeighted,hLeading,?_,hFormula⟩
  intro I hI ε hε
  refine compact_relative_leading_of_weighted (hF 0) hPos (fun e he => ?_) hI ε hε
  filter_upwards [hLeading 0 le_rfl e he] with n hn p
  simpa only [Real.rpow_zero,one_mul] using hn p

#print axioms nearCritical_profile_of_checked_reductions

end KiwiLean.R404.Triangular

