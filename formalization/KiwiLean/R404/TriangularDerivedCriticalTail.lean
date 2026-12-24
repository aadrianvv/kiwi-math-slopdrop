import KiwiLean.R404.TriangularConditionalProfileTheorem

/-! R404: derive existence and the value of the critical cumulative
tail from the literal exact-size limit. This removes a separate
critical-tail input; the spatial, Fourier and positivity suppliers
that produce the exact-size limit remain explicit. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace KiwiLean.R404.Triangular

theorem criticalCumulativeLimit_of_exactSize {L : ℝ}
    (exactSizes : Tendsto (fun n : ℕ => scaledCardinalityDiff 0 n criticalAtomParameter) atTop (𝓝 L)) :
    CriticalCumulativeLimit (L/sizeExponent) := by
  apply finiteClusterVolumeTail_tendsto_of_scaled_mass criticalAtomParameter (by norm_num [sizeExponent_eq])
  simpa only [scaledCardinalityDiff,diff,Nat.cast_zero,add_zero] using exactSizes

theorem criticalCumulativeLimit_of_cardinalityWindow {F : ℕ → ℝ → ℝ}
    (window : CardinalityWindowLimit F) : CriticalCumulativeLimit (F 0 0/sizeExponent) := by
  apply criticalCumulativeLimit_of_exactSize
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [window 0 {0} isCompact_singleton ε hε] with n h
  have h0 : cardinalityParameter n criticalAtomParameter = 0 := by
    simp [cardinalityParameter,criticalAtomParameter]
  have hm : cardinalityParameter n criticalAtomParameter ∈ ({0} : Set ℝ) := h0
  simpa only [Real.dist_eq,h0] using h criticalAtomParameter hm

/-- The conditional ranked statement no longer needs a cumulative
critical-tail theorem as an input. Its normalizing coefficient is now
the unique limit of the actual finite-cluster tail. -/
theorem nearCritical_profile_with_derived_critical_tail
    (spatial : JointSpatialFourierInputs) (fourier : ReferenceFourierInputs)
    (rectangles : ReferenceRectangleInputs) (positiveRecords : PositiveRecordInputs) :
    ∃ (cV : ℝ) (F : ℕ → ℝ → ℝ), 0 < cV ∧ CriticalCumulativeLimit cV ∧
      (∀ c, CriticalCumulativeLimit c → c = cV) ∧
      (∀ j, Continuous (F j)) ∧ (∀ x, 0 < F 0 x) ∧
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
  obtain ⟨_,F,_,_,_,_,_,window,_⟩ := nearCritical_compact_cardinality_profiles spatial
  let cV := F 0 0/sizeExponent
  have hc : CriticalCumulativeLimit cV := criticalCumulativeLimit_of_cardinalityWindow window
  obtain ⟨G,hG,hPos,hSmooth,hNorm,hRapid,hWeighted,hLeading,hRelative,hFormula⟩ :=
    nearCritical_profile_of_checked_reductions spatial fourier rectangles hc positiveRecords
  have hs : 0 < sizeExponent := by norm_num [sizeExponent_eq]
  have hc0 : 0 < cV := (mul_pos_iff_of_pos_left hs).mp (hNorm ▸ hPos 0)
  exact ⟨cV,G,hc0,hc,fun c h => tendsto_nhds_unique h hc,hG,hPos,hSmooth,hNorm,hRapid,
    hWeighted,hLeading,hRelative,hFormula⟩

#print axioms criticalCumulativeLimit_of_cardinalityWindow
#print axioms nearCritical_profile_with_derived_critical_tail

end KiwiLean.R404.Triangular

