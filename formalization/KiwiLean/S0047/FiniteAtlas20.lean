import KiwiLean.S0047.FiniteAtlas20Checks
import KiwiLean.S0047.FiniteAtlas16
namespace KiwiLean.S0047.FiniteAtlas20
open OAI.Saxl
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem narrow : FiniteCore.Narrow 10 4 := by
  refine FiniteCore.narrow_of_prefix (i:=10) (g:=4)
    (N:=20) (by decide) (endpointChar 10) (endpointChar_correct 10) X U
    order limit ?_ energy_all order_valid ?_
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    rw [source_rows]
    exact of_decide_eq_true (List.all_eq_true.mp source_all v hv)
  · change (quickPartitionRows 20 20).all (FiniteCore.narrowCheck 4
      (shortPairCheck 20 (endpointChar 10) X U (entries.map FiniteCore.Entry.cls) limit)) = true
    rw [FiniteCore.check_eq verified]
    exact target_all

theorem degree_20_optimal (a : Tableau 20 (finiteSource 10)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 4 _ _ a
  · have E : FiniteCore.stripDonor 4 = 6 := by decide +kernel
    rw [E]
    exact FiniteAtlas16.degree_16_optimal _
  · have E : FiniteCore.stripGap 4 = 4 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_20_optimal
end
end KiwiLean.S0047.FiniteAtlas20
