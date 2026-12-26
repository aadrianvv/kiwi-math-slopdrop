import KiwiLean.S0047.FiniteAtlas19Checks
import KiwiLean.S0047.FiniteAtlas15
namespace KiwiLean.S0047.FiniteAtlas19
open OAI.Saxl
noncomputable section

theorem narrow : FiniteCore.Narrow 9 4 := by
  apply FiniteCore.narrow_of_prefix (i:=9) (g:=4)
    (N:=19) (by decide) (endpointChar 9) (endpointChar_correct 9) X U
    order limit _ energy_all order_valid target_all
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [source_rows]
  exact of_decide_eq_true (List.all_eq_true.mp source_all v hv)

theorem degree_19_optimal (a : Tableau 19 (finiteSource 9)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 3 _ _ a
  · have E : FiniteCore.stripDonor 3 = 5 := by decide +kernel
    rw [E]
    exact FiniteAtlas15.degree_15_optimal _
  · have E : FiniteCore.stripGap 3 = 4 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_19_optimal
end
end KiwiLean.S0047.FiniteAtlas19
