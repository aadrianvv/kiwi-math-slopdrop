import KiwiLean.R404.TriangularCylinderBK
import KiwiLean.R404.TriangularFisherActualEnvelope
/-! The exact independent-site BK ingredient needed for FISHER (3). -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular
private theorem openHorizontalCrossing_read (s : ℕ) :
    ReadsColors (attachmentRectangle s) (openHorizontalCrossing s) := by
  intro a b hab
  have H (a b : Config) (h : Set.EqOn a b (attachmentRectangle s)) :
      a ∈ openHorizontalCrossing s → b ∈ openHorizontalCrossing s := by
    rintro ⟨r, hr⟩
    refine ⟨r, fun z hz => ?_⟩
    have hz' : z ∈ attachmentRectangle s := by
      obtain ⟨k, rfl⟩ := hz
      exact r.inside k
    exact (h hz').symm.trans (hr hz)
  exact ⟨H a b hab, H b a hab.symm⟩

private theorem openHorizontalCrossing_increasing (s : ℕ) :
    IncreasingColors (openHorizontalCrossing s) := by
  rintro a b ⟨r, hr⟩ h
  exact ⟨r, fun z hz => h z (hr hz)⟩

theorem disjointHorizontalCrossings_subset_BK (s n : ℕ) :
    disjointHorizontalCrossings s n ⊆ repeatedColorOccurrence (openHorizontalCrossing s) n := by
  rintro ω ⟨r, hr, hd⟩
  refine ⟨fun i => (r i).vertices, hd, ?_⟩
  intro i ω' h
  exact ⟨r i, fun z hz => (h hz).trans (hr i hz)⟩

theorem horizontalCrossingBK (s : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    HorizontalCrossingBK s p := by
  intro n _
  exact (measureReal_mono (disjointHorizontalCrossings_subset_BK s n)).trans
    (siteLaw_BK_repeated p (finite_attachmentRectangle s) (openHorizontalCrossing_read s)
      (openHorizontalCrossing_increasing s) n)

open RectangleCrossing in
theorem FisherPublishedInputs.of_arm_shield_blocker_strip {s t₀ : ℕ} {p : Set.Icc (0 : ℝ) 1}
    {K k cShield c₀ c₁ c₂ c₃ : ℝ}
    (upper : ∀ L : ℕ, 0 < L → L ≤ 4*s →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent))
    (lower : ∀ L : ℕ, 0 < L → L ≤ 4*s →
      k * (L : ℝ)^(-armExponent) ≤ (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω})
    (shield : ∀ t : ℕ, t₀ ≤ t → 480*t ≤ s → ∀ z, cShield ≤ (siteLaw p).real (closedCircuitRSWEvent z t))
    (blocker : c₀ ≤ (siteLaw p).real (closedVerticalCrossing s))
    (strip : ∀ (t : ℕ) (ht : 0 < t) (_ht' : t₀ ≤ t) (hlarge : 480*t ≤ s)
      (T : CrossingTrace s), (canonicalCrossing T).PreparedRSW ht hlarge
        (spacedStripColumns ht hlarge) p c₁ c₂ c₃) :
    FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ :=
  ⟨upper, lower, shield, blocker, horizontalCrossingBK s p, strip⟩


#print axioms horizontalCrossingBK
#print axioms FisherPublishedInputs.of_arm_shield_blocker_strip
end KiwiLean.R404.Triangular
