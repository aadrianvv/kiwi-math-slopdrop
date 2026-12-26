import KiwiLean.S0047.FiniteAtlas23Checks
import KiwiLean.S0047.FiniteAtlas17
namespace KiwiLean.S0047.FiniteAtlas23
open OAI.Saxl
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem narrow : FiniteCore.Narrow 13 6 := by
  refine FiniteCore.narrow_of_tall (i:=13) (g:=6)
    (N:=23) 7 (by decide) (by decide +kernel) (by decide) (by decide) directEndpoint (directEndpoint_correct 23) X U
    order limit ?_ energy_all order_valid ?_
  · apply sparse_source (n:=23) (canonicalTableau _ (finiteSource_card 13)) X norm_all
    rw [source_rows]
    exact source_all
  · change (quickPartitionRows 23 23).all (FiniteCore.tallCheck 6
      (shortPairCheck 23 directEndpoint X U (entries.map FiniteCore.Entry.cls) limit)) = true
    rw [FiniteCore.check_eq verified]
    exact target_all

theorem degree_23_optimal (a : Tableau 23 (finiteSource 13)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 7 _ _ a
  · have E : FiniteCore.stripDonor 7 = 7 := by decide +kernel
    rw [E]
    exact FiniteAtlas17.degree_17_optimal _
  · have E : FiniteCore.stripGap 7 = 6 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_23_optimal
end
end KiwiLean.S0047.FiniteAtlas23
