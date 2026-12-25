import KiwiLean.S0047.Finite14FastCheck00
import KiwiLean.S0047.Finite14FastCheck01
import KiwiLean.S0047.Finite14FastCheck02
import KiwiLean.S0047.Finite14FastCheck03
import KiwiLean.S0047.Finite14FastCheck04
import KiwiLean.S0047.Finite14FastCheck05
import KiwiLean.S0047.Finite14FastCheck06
import KiwiLean.S0047.Finite14FastCheck07
import KiwiLean.S0047.Finite14FastCheck08
import KiwiLean.S0047.Finite14FastCheck09
import KiwiLean.S0047.Finite14FastCheck10
import KiwiLean.S0047.Finite14FastCheck11
import KiwiLean.S0047.Finite14FastCheck12
import KiwiLean.S0047.Finite14FastCheck13
import KiwiLean.S0047.Finite14FastCheck14
import KiwiLean.S0047.Finite14FastCheck15
import KiwiLean.S0047.Finite14FastCheck16
import KiwiLean.S0047.Finite14FastCheck17
import KiwiLean.S0047.Finite14FastCheck18
import KiwiLean.S0047.Finite14FastCheck19
import KiwiLean.S0047.Finite14FastCheck20
import KiwiLean.S0047.Finite14FastCheck21
import KiwiLean.S0047.Finite14FastCheck22
import KiwiLean.S0047.Finite14FastCheck23
import KiwiLean.S0047.Finite14FastCheck24
import KiwiLean.S0047.Finite14FastCheck25
import KiwiLean.S0047.Finite14FastCheck26
import KiwiLean.S0047.Finite14FastCheck27
import KiwiLean.S0047.Finite14FastCheck28
import KiwiLean.S0047.Finite14FastCheck29
import KiwiLean.S0047.Finite14FastCheck30
import KiwiLean.S0047.Finite14FastCheck31
import KiwiLean.S0047.Finite14FastCheck32
import KiwiLean.S0047.Finite14FastCheck33
import KiwiLean.S0047.Finite14FastCheck34
import KiwiLean.S0047.Finite14FastCheck35
import KiwiLean.S0047.Finite14FastCheck36
import KiwiLean.S0047.Finite14FastCheck37
import KiwiLean.S0047.Finite14FastCheck38
import KiwiLean.S0047.Finite14FastCheck39
import KiwiLean.S0047.Finite14FastCheck40
import KiwiLean.S0047.Finite14FastCheck41
import KiwiLean.S0047.Finite14FastCheck42
import KiwiLean.S0047.CompactSmallCharSound
import KiwiLean.S0047.FinitePrefixShell
import KiwiLean.S0047.FinitePref14Order
namespace KiwiLean.S0047.Fourteen
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 19000
theorem cover : quickPartitionRows 14 14 = rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33 ++ rows34 ++ rows35 ++ rows36 ++ rows37 ++ rows38 ++ rows39 ++ rows40 ++ rows41 ++ rows42 :=by decide
theorem source_all : (quickPartitionRows 14 14).all sourceCheck=true:=by
  rw [cover]
  simp only [List.all_append,source00,source01,source02,source03,source04,source05,source06,source07,source08,source09,source10,source11,source12,source13,source14,source15,source16,source17,source18,source19,source20,source21,source22,source23,source24,source25,source26,source27,source28,source29,source30,source31,source32,source33,source34,source35,source36,source37,source38,source39,source40,source41,source42,Bool.and_true]
theorem target_all : (quickPartitionRows 14 14).all targetCheck=true:=by
  rw [cover]
  simp only [List.all_append,target00,target01,target02,target03,target04,target05,target06,target07,target08,target09,target10,target11,target12,target13,target14,target15,target16,target17,target18,target19,target20,target21,target22,target23,target24,target25,target26,target27,target28,target29,target30,target31,target32,target33,target34,target35,target36,target37,target38,target39,target40,target41,target42,Bool.and_true]
theorem energy_all (p : Bool):energy (quickClassCatalogue 14) (classSize 14) (twiceSignedRow p prefixX14)=prefixU14 p:=by
  rw [class_energy_ordered,cover]
  cases p
  · simp only [List.map_append,List.sum_append,energy00_false,energy01_false,energy02_false,energy03_false,energy04_false,energy05_false,energy06_false,energy07_false,energy08_false,energy09_false,energy10_false,energy11_false,energy12_false,energy13_false,energy14_false,energy15_false,energy16_false,energy17_false,energy18_false,energy19_false,energy20_false,energy21_false,energy22_false,energy23_false,energy24_false,energy25_false,energy26_false,energy27_false,energy28_false,energy29_false,energy30_false,energy31_false,energy32_false,energy33_false,energy34_false,energy35_false,energy36_false,energy37_false,energy38_false,energy39_false,energy40_false,energy41_false,energy42_false,prefixU14]
    decide
  · simp only [List.map_append,List.sum_append,energy00_true,energy01_true,energy02_true,energy03_true,energy04_true,energy05_true,energy06_true,energy07_true,energy08_true,energy09_true,energy10_true,energy11_true,energy12_true,energy13_true,energy14_true,energy15_true,energy16_true,energy17_true,energy18_true,energy19_true,energy20_true,energy21_true,energy22_true,energy23_true,energy24_true,energy25_true,energy26_true,energy27_true,energy28_true,energy29_true,energy30_true,energy31_true,energy32_true,energy33_true,energy34_true,energy35_true,energy36_true,energy37_true,energy38_true,energy39_true,energy40_true,energy41_true,energy42_true,prefixU14]
    decide
theorem degree_fourteen_optimal (a:Tableau 14 (finiteSource 4)):OptimalSplitSource a:=by
  apply complete_row_prefix_certificate a (by decide) (finiteSource_self_conjugate 4)
    (N:=14) (by decide) (compactChar 4) (compactChar_correct 4) prefixX14 prefixU14
    prefixOrder14 prefixLimit14 _ energy_all orderValid14 target_all
  intro u hu
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [finiteSource14_rows]
  exact of_decide_eq_true (List.all_eq_true.mp source_all v hv)
#print axioms degree_fourteen_optimal
end
end KiwiLean.S0047.Fourteen
