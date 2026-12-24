import KiwiLean.R192.StableWitnessOccurrence
import KiwiLean.R192.StrictMixedBoundFromAnchors
import KiwiLean.R192.CanonicalStableMixedBound

/-!
# R192 §2: strict Eq. (3) for the actual canonical stable pair

All anchor couplings represent the same canonical product law.
For the strict step, only the first of the chosen unequal
parameters needs the extra witnessed-pair event. That event
now has positive probability in its literal normalized pool.
No conditional matrix-law or pair-probability premise remains.
-/

set_option autoImplicit false

namespace KiwiLean.R192.StrictStableMixedBound

open MeasureTheory Matrix
open R192.ResolventMonotonicity R192.StableMatrixPositive R192.StableAnchorWitness
open R192.AnchorCloudReplacement R192.MixedBoundFromAnchors R192.StrictCountableReplacement
open R192.StrictMixedBoundFromAnchors R192.StrictGeometricPair R192.StableWitnessOccurrence
open R192.CanonicalStableMixedBound
open scoped MatrixOrder Matrix.Norms.L2Operator BigOperators

noncomputable section
variable {n : ℕ} {A : Type*} [MeasurableSpace A] [Nonempty A]
variable [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]

/-- The strict product bound on any actual active roster with two
unequal radii. The directional data and spanning/no-cover conditions
are retained; the normalized laws and strict event are constructed. -/
theorem strict_canonical_mixed (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤)
    (nonzero : ∀ u, dir u ≠ 0) (noCover : ¬ CoveredByLines (dir '' ν.support) n)
    (active : Finset (Fin n)) (radii : Fin n → ℝ) (positive : ∀ i ∈ active, 0 < radii i)
    {k l : Fin n} (hk : k ∈ active) (hl : l ∈ active) (unequal : radii k ≠ radii l) :
    (∏ i ∈ active, splitProbability α (radii i)) <
      ∫ x, rosterMixed (firstMatrix x) (secondMatrix x) active radii ∂canonicalPairLaw ν α dir := by
  let μ₀ := canonicalLaw ν α dir
  let μ := canonicalPairLaw ν α dir
  let _ : IsProbabilityMeasure μ₀ := canonicalLaw_probability ν α dir (fun i => (dc i).measurable)
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (μ₀.prod μ₀)
    infer_instance
  have firstPD : ∀ᵐ x ∂μ, (firstMatrix x).PosDef :=
    firstMatrix_posDef ν hα hα₁ dir dc bounded span
  have secondPD : ∀ᵐ x ∂μ, (secondMatrix x).PosDef :=
    secondMatrix_posDef ν hα hα₁ dir dc bounded span
  have family (a : ℝ) (ha : 0 < a) :
      Nonempty (AnchorCloudWitness (Ξ := BandPool A) (ι := ℤ × ℕ) α firstMatrix secondMatrix μ a) :=
    anchorCloudWitness ν hα hα₁ ha dir dc bounded span
  have weak := anchorReplacement_of_clouds paddedBandEquiv measurable_firstMatrix measurable_secondMatrix family
  let W := anchorCloudData ν hα hα₁ (positive k hk) dir dc bounded span
  have event : 0 < W.uncoloredLaw {pool | HasWitness (W.atoms pool)} :=
    positive_normalized_witness ν hα hα₁ (positive k hk) dir dc bounded span nonzero noCover
  exact strict_expected_roster_of_cloud paddedBandEquiv weak measurable_firstMatrix measurable_secondMatrix
    firstPD secondPD positive hk hl unequal W event

omit [MeasurableSpace A] [Nonempty A] [TopologicalSpace A] [SecondCountableTopology A]
    [OpensMeasurableSpace A] in
/-- The original full-slot shape on the actual real Euclidean unit
directions. Neither a coupling assertion nor a probability of choosing
a pair is a hypothesis of this theorem. -/
theorem unit_sphere_strict_mixed [Nonempty (Fin n)]
    (ν : Measure (UnitDirections (Fin n))) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    (noCover : ¬ CoveredByLines (Subtype.val '' ν.support) n)
    (radii : Fin n → ℝ) (positive : ∀ i, 0 < radii i)
    {k l : Fin n} (unequal : radii k ≠ radii l) :
    (∏ i : Fin n, (1 + (radii i) ^ α)⁻¹) <
      ∫ x, R192.MixedDiscriminantNormalized.mixed
        (fun i => reweight (radii i) (R192.PositiveAnchorChange.anchorMatrix
          (firstMatrix x) (secondMatrix x) 1)) ∂canonicalPairLaw ν α Subtype.val := by
  have continuousCoordinate (i : Fin n) : Continuous (fun u : UnitDirections (Fin n) => u.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have nonzero (u : UnitDirections (Fin n)) : u.val ≠ 0 := by
    intro zero
    have normOne := u.property
    rw [zero] at normOne
    simp at normOne
  simpa only [splitProbability, rosterMixed_univ] using
    strict_canonical_mixed ν hα hα₁ Subtype.val continuousCoordinate unitDirection_bounded
      span nonzero noCover Finset.univ radii (fun i _ => positive i)
      (Finset.mem_univ k) (Finset.mem_univ l) unequal

end
end KiwiLean.R192.StrictStableMixedBound
