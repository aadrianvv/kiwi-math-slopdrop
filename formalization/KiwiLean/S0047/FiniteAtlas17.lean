import KiwiLean.S0047.FiniteAtlas17Checks
import KiwiLean.S0047.FiniteAtlas15
namespace KiwiLean.S0047.FiniteAtlas17
open OAI.Saxl
noncomputable section

theorem narrow : FiniteCore.Narrow 7 2 := by
  apply FiniteCore.narrow_of_prefix (i:=7) (g:=2)
    (N:=17) (by decide) (compactChar 7) (compactChar_correct 7) X U
    order limit _ energy_all order_valid target_all
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [source_rows]
  exact of_decide_eq_true (List.all_eq_true.mp source_all v hv)

theorem degree_17_optimal (a : Tableau 17 (finiteSource 7)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 1 _ _ a
  · have E : FiniteCore.stripDonor 1 = 5 := by decide +kernel
    rw [E]
    exact FiniteAtlas15.degree_15_optimal _
  · have E : FiniteCore.stripGap 1 = 2 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_17_optimal
end
end KiwiLean.S0047.FiniteAtlas17
