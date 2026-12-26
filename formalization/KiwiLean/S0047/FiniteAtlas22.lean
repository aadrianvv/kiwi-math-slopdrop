import KiwiLean.S0047.FiniteAtlas22Checks
import KiwiLean.S0047.FiniteAtlas15
namespace KiwiLean.S0047.FiniteAtlas22
open OAI.Saxl
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem narrow : FiniteCore.Narrow 12 7 := by
  refine FiniteCore.narrow_of_prefix (i:=12) (g:=7)
    (N:=22) (by decide) directEndpoint (directEndpoint_correct 22) X U
    order limit ?_ energy_all order_valid ?_
  · apply sparse_source (n:=22) (canonicalTableau _ (finiteSource_card 12)) X norm_all
    rw [source_rows]
    exact source_all
  · change (quickPartitionRows 22 22).all (FiniteCore.narrowCheck 7
      (shortPairCheck 22 directEndpoint X U (entries.map FiniteCore.Entry.cls) limit)) = true
    rw [FiniteCore.check_eq verified]
    exact target_all

theorem degree_22_optimal (a : Tableau 22 (finiteSource 12)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 6 _ _ a
  · have E : FiniteCore.stripDonor 6 = 5 := by decide +kernel
    rw [E]
    exact FiniteAtlas15.degree_15_optimal _
  · have E : FiniteCore.stripGap 6 = 7 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_22_optimal
end
end KiwiLean.S0047.FiniteAtlas22
