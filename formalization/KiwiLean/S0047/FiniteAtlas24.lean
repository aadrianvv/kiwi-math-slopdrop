import KiwiLean.S0047.FiniteAtlas24Checks
import KiwiLean.S0047.FiniteAtlas22
namespace KiwiLean.S0047.FiniteAtlas24
open OAI.Saxl
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem narrow : FiniteCore.Narrow 14 2 := by
  refine FiniteCore.narrow_of_bounded (i:=14) (g:=2)
    (N:=24) 8 (by decide) (by decide +kernel) (by decide) (by decide) (by decide) directEndpoint (directEndpoint_correct 24) X U
    order limit ?_ energy_all order_valid ?_
  · apply sparse_source (n:=24) (canonicalTableau _ (finiteSource_card 14)) X norm_all
    rw [source_rows]
    exact source_all
  · change (quickPartitionRows 24 24).all (FiniteCore.boundedCheck 24 2
      (shortPairCheck 24 directEndpoint X U (entries.map FiniteCore.Entry.cls) limit)) = true
    rw [FiniteCore.check_eq verified]
    exact target_all

theorem degree_24_optimal (a : Tableau 24 (finiteSource 14)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 8 _ _ a
  · have E : FiniteCore.stripDonor 8 = 12 := by decide +kernel
    rw [E]
    exact FiniteAtlas22.degree_22_optimal _
  · have E : FiniteCore.stripGap 8 = 2 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_24_optimal
end
end KiwiLean.S0047.FiniteAtlas24
