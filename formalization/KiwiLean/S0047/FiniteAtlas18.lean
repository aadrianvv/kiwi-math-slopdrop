import KiwiLean.S0047.FiniteAtlas18Checks
import KiwiLean.S0047.FiniteAtlas16
namespace KiwiLean.S0047.FiniteAtlas18
open OAI.Saxl
noncomputable section

theorem narrow : FiniteCore.Narrow 8 2 := by
  apply FiniteCore.narrow_of_prefix (i:=8) (g:=2)
    (N:=18) (by decide) (endpointChar 8) (endpointChar_correct 8) X U
    order limit _ energy_all order_valid target_all
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [source_rows]
  exact of_decide_eq_true (List.all_eq_true.mp source_all v hv)

theorem degree_18_optimal (a : Tableau 18 (finiteSource 8)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 2 _ _ a
  · have E : FiniteCore.stripDonor 2 = 6 := by decide +kernel
    rw [E]
    exact FiniteAtlas16.degree_16_optimal _
  · have E : FiniteCore.stripGap 2 = 2 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_18_optimal
end
end KiwiLean.S0047.FiniteAtlas18
