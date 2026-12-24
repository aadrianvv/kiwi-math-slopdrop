import KiwiLean.R400.BESmallCover
import KiwiLean.R400.BEFromTauCeti

/-!
# A real BE comparison cover below 1/39

The only external Jordan supplier is the historical TauCeti theorem
used in BEFromTauCeti. The parameter estimate is strict.
-/

namespace KiwiLean.R400.BEActualSmallCover

open BEChartCover BEFromTauCeti BESmallCover UpperExtremal

theorem exists_small_real_cover :
    ∃ a : ℝ, 1 < a ∧ coveringParameter a < 1/39 ∧ HasRealCover (coveringParameter a) := by
  obtain ⟨f, hc, ha, hi, hclosed, hreal, hinf⟩ := exists_compact_chart
  exact small_cover_of_compact_chart hc ha hi hclosed hreal hinf

end KiwiLean.R400.BEActualSmallCover
