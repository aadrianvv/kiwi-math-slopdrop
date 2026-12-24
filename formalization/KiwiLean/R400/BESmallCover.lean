import KiwiLean.R400.BEChartCover
import KiwiLean.R400.BEPhaseBound

/-!
# Simultaneous construction of the comparison cover and its strict bound

The same ordered chart supplies the reflected lambda covering and
the disk arcs used in the harmonic comparison. The input is only a
compact Jordan parametrization with its missing vertex at infinity.
-/

namespace KiwiLean.R400.BESmallCover

open Complex Set Filter Topology Bornology Function
open BECompactQuadrilateral BEJordanBoundary BEFiniteFrontier ReflectedSlit
open BECuspCharts BECuspRates BEOrderedNormalization BECompactEndsFromAffine
open BEOrderedChartFromCompact BEChartCover UpperExtremal
open scoped Topology

theorem small_cover_of_compact_chart {f : ℂ → ℂ}
    (hc : ContinuousOn f closedUpper) (ha : AnalyticOnNhd ℂ f upperHalf)
    (hi : BijOn f upperHalf compactDomain)
    (hclosed : BijOn f closedUpper (closure compactDomain \ {0}))
    (hreal : BijOn f {z : ℂ | z.im = 0} (frontier compactDomain \ {0}))
    (hinf : Tendsto f (cobounded ℂ ⊓ 𝓟 closedUpper) (𝓝 0)) :
    ∃ a : ℝ, 1 < a ∧ coveringParameter a < 1/39 ∧ HasRealCover (coveringParameter a) := by
  obtain ⟨b₀, b₁, b₂, h₀, h₁, F, eq, tip, corner, mid, bottom⟩ :=
    exists_ordered_chart_full hc ha hi hclosed.1 hreal
  have apos := parameter_gt_one h₀ h₁
  obtain ⟨H, data⟩ :=
    BEClosedInverse.exists_data h₁ F hc hi hclosed hinf eq tip corner mid bottom
  obtain ⟨G, coords⟩ := BETileInverse.coordinates h₁ F hc hclosed hinf eq bottom
  have ends := normalizedEnds_of_compact apos (compact_boundary h₀ h₁ hc hinf F eq)
  exact ⟨parameter b₀ b₁ b₂, apos, BEPhaseBound.parameter_small apos data,
    cover_of_coordinates apos (normalize h₁ F) ends coords⟩

end KiwiLean.R400.BESmallCover
