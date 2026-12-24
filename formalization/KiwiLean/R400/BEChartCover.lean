import KiwiLean.R400.BEPuncturedSource
import KiwiLean.R400.BETileInverse
import KiwiLean.R400.BECoveringCriterion
import KiwiLean.R400.FixedOppositeCover

/-!
# From a compact Jordan chart to a real normalized covering

The map with two filled cusp values is the same holomorphic function
used in the upper-bound construction. On its punctured source it is
the reflected lambda profile in the original exterior coordinate, so
the inverse tile and the uniform-section theorem apply to it directly.
-/

namespace KiwiLean.R400.BEChartCover

open Complex Set Metric Filter Topology Bornology Function
open BECompactQuadrilateral BEJordanBoundary BEFiniteFrontier ReflectedSlit
open BECuspCharts BECuspRates BEOrderedNormalization BECompactEndsFromAffine
open BEOrderedChartFromCompact BEPuncturedSource BESymmetricTile ThetaSlitBridge
open UpperExtremal FixedOppositeCover
open scoped Topology ComplexConjugate

noncomputable section

/-- An actual comparison cover in the units of the fixed-count proof.
There is no assertion of the strict numerical upper bound here. -/
def HasRealCover (μ : ℝ) : Prop :=
  ∃ (h : ℂ → ℂ) (q : Pair μ h), IsCoveringMap q.restrict ∧
    (∀ z ∈ unitDisk, h (conj z) = conj (h z)) ∧ markedRadius h = μ

theorem cover_of_coordinates {a : ℝ} (ha : 1 < a) (φ : NormalizedQuadrilateral a)
    (ends : NormalizedEndData φ)
    {G : ℂ → ℂ} (coords : Coordinates (exteriorAway a) (exteriorMap thetaUpperModularData φ) G) :
    HasRealCover (coveringParameter a) := by
  let μ := coveringParameter a
  obtain ⟨pos, small⟩ := coveringParameter_bounds ha
  let D := thetaPuncturedSlitData ha φ (cuspLimits_of_normalized_ends ha φ ends)
  let T := ReflectedMap.ofPuncturedSlit pos small D
  let h := extremalMap T
  have inside {z : ℂ} (hz : z ∈ FixedOppositeRemovableLift.unitDisk) : z ∈ unitDisk := by
    rw [mem_ball, dist_zero_right] at hz
    exact hz
  have q : Pair μ h := by
    refine ⟨pos, small, fun _ hz => extremalMap_analytic pos.le small T _ (inside hz),
      fun _ hz => (extremalMap_zero_iff pos.le small T (inside hz)).mp,
      fun _ hz => (extremalMap_one_iff pos.le small T (inside hz)).mp, ?_, ?_⟩
    · simpa only [Nat.cast_ofNat] using extremalMap_double_zero pos.le small T
    · simpa only [Nat.cast_one] using extremalMap_simple_one pos.le small T
  have identity (z : ℂ) (hz : z ∈ disk μ) :
      h z = exteriorMap thetaUpperModularData φ (old μ z) := by
    obtain ⟨nz, other⟩ := nonmarks ha hz
    change completeSlit μ D.raw (regularCoordinate μ z) = _
    rw [completeSlit, Function.update_of_ne other, Function.update_of_ne nz]
    rfl
  have coord := transport ha coords identity
  refine ⟨h, q, ?_, ?_, extremalMap_markedRadius pos.le small T⟩
  · exact BECoveringCriterion.covering coord (disk_open μ)
      (fun z hz => extremalMap_analytic pos.le small T z hz.1) q.restrict q.read
  · intro z hz
    by_cases left : z = -(μ:ℂ)
    · rw [left, map_neg, conj_ofReal, q.at_zero, map_zero]
    by_cases right : z = (μ:ℂ)
    · rw [right, conj_ofReal, q.at_one, map_one]
    exact coord.symmetric z ⟨hz, left, right⟩

/-- No prescribed prevertices, side matching, cusp rate, or lifting
data are required of the Jordan supplier. -/
theorem cover_of_compact_chart {f : ℂ → ℂ}
    (hc : ContinuousOn f closedUpper) (ha : AnalyticOnNhd ℂ f upperHalf)
    (hi : BijOn f upperHalf compactDomain)
    (hclosed : BijOn f closedUpper (closure compactDomain \ {0}))
    (hreal : BijOn f {z : ℂ | z.im = 0} (frontier compactDomain \ {0}))
    (hinf : Tendsto f (cobounded ℂ ⊓ 𝓟 closedUpper) (𝓝 0)) :
    ∃ a : ℝ, 1 < a ∧ HasRealCover (coveringParameter a) := by
  obtain ⟨b₀, b₁, b₂, h₀, h₁, F, eq, bottom⟩ :=
    exists_ordered_chart_with_bottom hc ha hi hclosed.1 hreal
  have apos := parameter_gt_one h₀ h₁
  obtain ⟨G, coords⟩ := BETileInverse.coordinates h₁ F hc hclosed hinf eq bottom
  have ends := normalizedEnds_of_compact apos (compact_boundary h₀ h₁ hc hinf F eq)
  exact ⟨parameter b₀ b₁ b₂, apos, cover_of_coordinates apos (normalize h₁ F) ends coords⟩

end
end KiwiLean.R400.BEChartCover
