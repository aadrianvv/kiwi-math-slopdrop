import KiwiLean.S0047.Finite12FastCheck00
import KiwiLean.S0047.Finite12FastCheck01
import KiwiLean.S0047.Finite12FastCheck02
import KiwiLean.S0047.Finite12FastCheck03
import KiwiLean.S0047.Finite12FastCheck04
import KiwiLean.S0047.Finite12FastCheck05
import KiwiLean.S0047.Finite12FastCheck06
import KiwiLean.S0047.Finite12FastCheck07
import KiwiLean.S0047.Finite12FastCheck08
import KiwiLean.S0047.Finite12FastCheck09
import KiwiLean.S0047.Finite12FastCheck10
import KiwiLean.S0047.Finite12FastCheck11
import KiwiLean.S0047.Finite12FastCheck12
import KiwiLean.S0047.Finite12FastCheck13
import KiwiLean.S0047.Finite12FastCheck14
import KiwiLean.S0047.Finite12FastCheck15
import KiwiLean.S0047.Finite12FastCheck16
import KiwiLean.S0047.Finite12FastCheck17
import KiwiLean.S0047.Finite12FastCheck18
import KiwiLean.S0047.Finite12FastCheck19
import KiwiLean.S0047.Finite12FastCheck20
import KiwiLean.S0047.Finite12FastCheck21
import KiwiLean.S0047.Finite12FastCheck22
import KiwiLean.S0047.Finite12FastCheck23
import KiwiLean.S0047.Finite12FastCheck24
import KiwiLean.S0047.Finite12FastCheck25
import KiwiLean.S0047.Finite12FastCheck26
import KiwiLean.S0047.FinitePrefixShell
import KiwiLean.S0047.FinitePref12Order
namespace KiwiLean.S0047.Twelve
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 19000
theorem cover : quickPartitionRows 12 12 = rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 :=by decide
theorem source_all : (quickPartitionRows 12 12).all sourceCheck=true:=by
  rw [cover]
  simp only [List.all_append,source00,source01,source02,source03,source04,source05,source06,source07,source08,source09,source10,source11,source12,source13,source14,source15,source16,source17,source18,source19,source20,source21,source22,source23,source24,source25,source26,Bool.and_true]
theorem target_all : (quickPartitionRows 12 12).all targetCheck=true:=by
  rw [cover]
  simp only [List.all_append,target00,target01,target02,target03,target04,target05,target06,target07,target08,target09,target10,target11,target12,target13,target14,target15,target16,target17,target18,target19,target20,target21,target22,target23,target24,target25,target26,Bool.and_true]
theorem energy_all (p : Bool):energy (quickClassCatalogue 12) (classSize 12) (twiceSignedRow p prefixX12)=prefixU12 p:=by
  rw [class_energy_ordered,cover]
  cases p
  · simp only [List.map_append,List.sum_append,energy00_false,energy01_false,energy02_false,energy03_false,energy04_false,energy05_false,energy06_false,energy07_false,energy08_false,energy09_false,energy10_false,energy11_false,energy12_false,energy13_false,energy14_false,energy15_false,energy16_false,energy17_false,energy18_false,energy19_false,energy20_false,energy21_false,energy22_false,energy23_false,energy24_false,energy25_false,energy26_false,prefixU12]
    decide
  · simp only [List.map_append,List.sum_append,energy00_true,energy01_true,energy02_true,energy03_true,energy04_true,energy05_true,energy06_true,energy07_true,energy08_true,energy09_true,energy10_true,energy11_true,energy12_true,energy13_true,energy14_true,energy15_true,energy16_true,energy17_true,energy18_true,energy19_true,energy20_true,energy21_true,energy22_true,energy23_true,energy24_true,energy25_true,energy26_true,prefixU12]
    decide
theorem degree_twelve_optimal (a:Tableau 12 (finiteSource 2)):OptimalSplitSource a:=by
  apply complete_row_prefix_certificate a (by decide) (finiteSource_self_conjugate 2)
    (N:=12) (by decide) (fastSmallChar 2) (fastSmallChar_correct 2) prefixX12 prefixU12
    prefixOrder12 prefixLimit12 _ energy_all orderValid12 target_all
  intro u hu
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [finiteSource12_rows]
  exact of_decide_eq_true (List.all_eq_true.mp source_all v hv)
#print axioms degree_twelve_optimal
end
end KiwiLean.S0047.Twelve
