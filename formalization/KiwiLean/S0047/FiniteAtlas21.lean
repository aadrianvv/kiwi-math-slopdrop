import KiwiLean.S0047.FiniteAtlas21Checks
import KiwiLean.S0047.FiniteAtlas19
namespace KiwiLean.S0047.FiniteAtlas21
open OAI.Saxl
noncomputable section

theorem narrow : FiniteCore.Narrow 11 2 := by
  refine FiniteCore.narrow_of_prefix (i:=11) (g:=2)
    (N:=21) (by decide) directEndpoint (directEndpoint_correct 21) X U
    order limit ?_ energy_all order_valid ?_
  · intro u hu
    rw [←finite_evenEndpoint 11 u hu]
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    rw [source_rows]
    exact of_decide_eq_true (List.all_eq_true.mp source_all v hv)
  · change (quickPartitionRows 21 21).all (FiniteCore.narrowCheck 2
      (shortPairCheck 21 directEndpoint X U (entries.map FiniteCore.Entry.cls) limit)) = true
    rw [FiniteCore.check_eq verified]
    exact target_all

theorem degree_21_optimal (a : Tableau 21 (finiteSource 11)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 5 _ _ a
  · have E : FiniteCore.stripDonor 5 = 9 := by decide +kernel
    rw [E]
    exact FiniteAtlas19.degree_19_optimal _
  · have E : FiniteCore.stripGap 5 = 2 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_21_optimal
end
end KiwiLean.S0047.FiniteAtlas21
