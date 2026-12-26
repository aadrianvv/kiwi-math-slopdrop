import KiwiLean.S0047.FiniteAtlas25Checks
import KiwiLean.S0047.FiniteAtlas23
namespace KiwiLean.S0047.FiniteAtlas25
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem narrow : FiniteCore.Narrow 15 2 := by
  refine FiniteCore.narrow_of_six_rows (i:=15) (g:=2)
    (N:=25) 9 (by decide) (by decide +kernel) (by decide) (by decide) (by decide) directEndpoint (directEndpoint_correct 25) X U
    order limit ?_ energy_all order_valid ?_
  · apply sparse_source (n:=25) (canonicalTableau _ (finiteSource_card 15)) X norm_all
    rw [source_rows]
    exact source_all
  · change (quickPartitionRows 25 25).all (FiniteCore.sixRowsCheck 25 2
      (shortPairCheck 25 directEndpoint X U (entries.map FiniteCore.Entry.cls) limit)) = true
    rw [FiniteCore.check_eq verified]
    exact target_all

theorem degree_25_optimal (a : Tableau 25 (finiteSource 15)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 9 _ _ a
  · have E : FiniteCore.stripDonor 9 = 13 := by decide +kernel
    rw [E]
    exact FiniteAtlas23.degree_23_optimal _
  · have E : FiniteCore.stripGap 9 = 2 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_25_optimal
end
end KiwiLean.S0047.FiniteAtlas25
