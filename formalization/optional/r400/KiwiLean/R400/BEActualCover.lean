import KiwiLean.R400.BEChartCover
import KiwiLean.R400.BEFromTauCeti

/-!
# Existence of a real two-puncture covering in BE normalization

The Jordan extension supplier is the historical TauCeti theorem used
in BEFromTauCeti. This proves the covering, not the numerical upper
bound on its parameter.
-/

namespace KiwiLean.R400.BEActualCover

open BEChartCover BEFromTauCeti UpperExtremal

theorem exists_real_cover :
    ∃ a : ℝ, 1 < a ∧ HasRealCover (coveringParameter a) := by
  obtain ⟨f, hc, ha, hi, hclosed, hreal, hinf⟩ := exists_compact_chart
  exact cover_of_compact_chart hc ha hi hclosed hreal hinf

end KiwiLean.R400.BEActualCover
