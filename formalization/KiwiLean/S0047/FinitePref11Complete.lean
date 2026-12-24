import KiwiLean.S0047.FinitePref11Batch00
import KiwiLean.S0047.FinitePref11Batch01
import KiwiLean.S0047.FinitePref11Batch02
import KiwiLean.S0047.FinitePref11Batch03
import KiwiLean.S0047.FinitePref11Batch04
import KiwiLean.S0047.FinitePref11Batch05
import KiwiLean.S0047.FinitePref11Batch06
import KiwiLean.S0047.FinitePref11Batch07
import KiwiLean.S0047.FinitePref11Batch08
import KiwiLean.S0047.FinitePref11Batch09
import KiwiLean.S0047.FinitePref11Batch10
import KiwiLean.S0047.FinitePref11Batch11
import KiwiLean.S0047.FinitePref11Tranche00
namespace KiwiLean.S0047
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
theorem prefCover11 : quickPartitionRows 11 11 = pref11_0 ++ pref11_1 ++ pref11_2 ++ pref11_3 ++ pref11_4 ++ pref11_5 ++ pref11_6 ++ pref11_7 ++ pref11_8 ++ pref11_9 ++ pref11_10 ++ pref11_11 ++ pref11_12 ++ pref11_13 ++ pref11_14 ++ pref11_15 ++ pref11_16 := by decide
theorem prefValid11_source : (quickPartitionRows 11 11).all srcCheck11 = true := by
  rw [prefCover11]
  simp only [List.all_append,pref11_0_source,pref11_1_source,pref11_2_source,pref11_3_source,pref11_4_source,pref11_5_source,pref11_6_source,pref11_7_source,pref11_8_source,pref11_9_source,pref11_10_source,pref11_11_source,pref11_12_source,pref11_13_source,pref11_14_source,pref11_15_source,pref11_16_source,Bool.and_true]
theorem prefValid11_target : (quickPartitionRows 11 11).all rowCheck11 = true := by
  rw [prefCover11]
  simp only [List.all_append,pref11_0_target,pref11_1_target,pref11_2_target,pref11_3_target,pref11_4_target,pref11_5_target,pref11_6_target,pref11_7_target,pref11_8_target,pref11_9_target,pref11_10_target,pref11_11_target,pref11_12_target,pref11_13_target,pref11_14_target,pref11_15_target,pref11_16_target,Bool.and_true]
theorem degree_11_optimal_split_square (a : Tableau 11 (finiteSource 1)) : OptimalSplitSource a := by
  apply complete_row_prefix_certificate a (by decide) (finiteSource_self_conjugate 1)
    (N:=11) (by decide) (fastSmallChar 1) (fastSmallChar_correct 1) prefixX11 prefixU11
    prefixOrder11 prefixLimit11 _ energyValid11 orderValid11 prefValid11_target
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [finiteSource11_rows]
  exact of_decide_eq_true (List.all_eq_true.mp prefValid11_source v hv)
#print axioms degree_11_optimal_split_square
end
end KiwiLean.S0047
