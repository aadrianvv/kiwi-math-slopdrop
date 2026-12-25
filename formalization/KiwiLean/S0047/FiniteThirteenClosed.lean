import KiwiLean.S0047.Finite13FastCheck00
import KiwiLean.S0047.Finite13FastCheck01
import KiwiLean.S0047.Finite13FastCheck02
import KiwiLean.S0047.Finite13FastCheck03
import KiwiLean.S0047.Finite13FastCheck04
import KiwiLean.S0047.Finite13FastCheck05
import KiwiLean.S0047.Finite13FastCheck06
import KiwiLean.S0047.Finite13Packed00
import KiwiLean.S0047.Finite13Packed01
import KiwiLean.S0047.Finite13Packed02
import KiwiLean.S0047.Finite13Packed03
import KiwiLean.S0047.Finite13Packed04
import KiwiLean.S0047.Finite13Packed05
import KiwiLean.S0047.CompactSmallCharSound
import KiwiLean.S0047.FinitePrefixShell
import KiwiLean.S0047.FinitePref13Order
namespace KiwiLean.S0047.Thirteen
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 19000
theorem cover : quickPartitionRows 13 13 = rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ ThirteenPacked.rows07 ++ ThirteenPacked.rows08 ++ ThirteenPacked.rows09 ++ ThirteenPacked.rows10 ++ ThirteenPacked.rows11 ++ ThirteenPacked.rows12 ++ ThirteenPacked.rows13 ++ ThirteenPacked.rows14 ++ ThirteenPacked.rows15 ++ ThirteenPacked.rows16 ++ ThirteenPacked.rows17 ++ ThirteenPacked.rows18 ++ ThirteenPacked.rows19 ++ ThirteenPacked.rows20 ++ ThirteenPacked.rows21 ++ ThirteenPacked.rows22 ++ ThirteenPacked.rows23 ++ ThirteenPacked.rows24 ++ ThirteenPacked.rows25 ++ ThirteenPacked.rows26 ++ ThirteenPacked.rows27 ++ ThirteenPacked.rows28 ++ ThirteenPacked.rows29 ++ ThirteenPacked.rows30 ++ ThirteenPacked.rows31 ++ ThirteenPacked.rows32 ++ ThirteenPacked.rows33 ++ ThirteenPacked.rows34 ++ ThirteenPacked.rows35 :=by decide
private lemma source_equals_packed : sourceCheck=ThirteenPacked.sourceCheck := by
  funext v
  simp only [sourceCheck,ThirteenPacked.sourceCheck,compact_eq_fast]

theorem source_all : (quickPartitionRows 13 13).all sourceCheck=true:=by
  have sourcePacked07 : ThirteenPacked.rows07.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source07
  have sourcePacked08 : ThirteenPacked.rows08.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source08
  have sourcePacked09 : ThirteenPacked.rows09.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source09
  have sourcePacked10 : ThirteenPacked.rows10.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source10
  have sourcePacked11 : ThirteenPacked.rows11.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source11
  have sourcePacked12 : ThirteenPacked.rows12.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source12
  have sourcePacked13 : ThirteenPacked.rows13.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source13
  have sourcePacked14 : ThirteenPacked.rows14.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source14
  have sourcePacked15 : ThirteenPacked.rows15.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source15
  have sourcePacked16 : ThirteenPacked.rows16.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source16
  have sourcePacked17 : ThirteenPacked.rows17.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source17
  have sourcePacked18 : ThirteenPacked.rows18.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source18
  have sourcePacked19 : ThirteenPacked.rows19.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source19
  have sourcePacked20 : ThirteenPacked.rows20.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source20
  have sourcePacked21 : ThirteenPacked.rows21.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source21
  have sourcePacked22 : ThirteenPacked.rows22.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source22
  have sourcePacked23 : ThirteenPacked.rows23.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source23
  have sourcePacked24 : ThirteenPacked.rows24.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source24
  have sourcePacked25 : ThirteenPacked.rows25.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source25
  have sourcePacked26 : ThirteenPacked.rows26.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source26
  have sourcePacked27 : ThirteenPacked.rows27.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source27
  have sourcePacked28 : ThirteenPacked.rows28.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source28
  have sourcePacked29 : ThirteenPacked.rows29.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source29
  have sourcePacked30 : ThirteenPacked.rows30.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source30
  have sourcePacked31 : ThirteenPacked.rows31.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source31
  have sourcePacked32 : ThirteenPacked.rows32.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source32
  have sourcePacked33 : ThirteenPacked.rows33.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source33
  have sourcePacked34 : ThirteenPacked.rows34.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source34
  have sourcePacked35 : ThirteenPacked.rows35.all sourceCheck=true := by
    rw [source_equals_packed]
    exact ThirteenPacked.source35
  rw [cover]
  simp only [List.all_append,source00,source01,source02,source03,source04,source05,source06,sourcePacked07,sourcePacked08,sourcePacked09,sourcePacked10,sourcePacked11,sourcePacked12,sourcePacked13,sourcePacked14,sourcePacked15,sourcePacked16,sourcePacked17,sourcePacked18,sourcePacked19,sourcePacked20,sourcePacked21,sourcePacked22,sourcePacked23,sourcePacked24,sourcePacked25,sourcePacked26,sourcePacked27,sourcePacked28,sourcePacked29,sourcePacked30,sourcePacked31,sourcePacked32,sourcePacked33,sourcePacked34,sourcePacked35,Bool.and_true]
private lemma target_equals_packed : targetCheck=ThirteenPacked.targetCheck := by
  simp only [targetCheck,ThirteenPacked.targetCheck,compact_eq_fast]

theorem target_all : (quickPartitionRows 13 13).all targetCheck=true:=by
  have targetPacked07 : ThirteenPacked.rows07.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target07
  have targetPacked08 : ThirteenPacked.rows08.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target08
  have targetPacked09 : ThirteenPacked.rows09.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target09
  have targetPacked10 : ThirteenPacked.rows10.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target10
  have targetPacked11 : ThirteenPacked.rows11.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target11
  have targetPacked12 : ThirteenPacked.rows12.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target12
  have targetPacked13 : ThirteenPacked.rows13.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target13
  have targetPacked14 : ThirteenPacked.rows14.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target14
  have targetPacked15 : ThirteenPacked.rows15.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target15
  have targetPacked16 : ThirteenPacked.rows16.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target16
  have targetPacked17 : ThirteenPacked.rows17.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target17
  have targetPacked18 : ThirteenPacked.rows18.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target18
  have targetPacked19 : ThirteenPacked.rows19.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target19
  have targetPacked20 : ThirteenPacked.rows20.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target20
  have targetPacked21 : ThirteenPacked.rows21.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target21
  have targetPacked22 : ThirteenPacked.rows22.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target22
  have targetPacked23 : ThirteenPacked.rows23.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target23
  have targetPacked24 : ThirteenPacked.rows24.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target24
  have targetPacked25 : ThirteenPacked.rows25.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target25
  have targetPacked26 : ThirteenPacked.rows26.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target26
  have targetPacked27 : ThirteenPacked.rows27.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target27
  have targetPacked28 : ThirteenPacked.rows28.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target28
  have targetPacked29 : ThirteenPacked.rows29.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target29
  have targetPacked30 : ThirteenPacked.rows30.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target30
  have targetPacked31 : ThirteenPacked.rows31.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target31
  have targetPacked32 : ThirteenPacked.rows32.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target32
  have targetPacked33 : ThirteenPacked.rows33.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target33
  have targetPacked34 : ThirteenPacked.rows34.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target34
  have targetPacked35 : ThirteenPacked.rows35.all targetCheck=true := by
    rw [target_equals_packed]
    exact ThirteenPacked.target35
  rw [cover]
  simp only [List.all_append,target00,target01,target02,target03,target04,target05,target06,targetPacked07,targetPacked08,targetPacked09,targetPacked10,targetPacked11,targetPacked12,targetPacked13,targetPacked14,targetPacked15,targetPacked16,targetPacked17,targetPacked18,targetPacked19,targetPacked20,targetPacked21,targetPacked22,targetPacked23,targetPacked24,targetPacked25,targetPacked26,targetPacked27,targetPacked28,targetPacked29,targetPacked30,targetPacked31,targetPacked32,targetPacked33,targetPacked34,targetPacked35,Bool.and_true]
theorem energy_all (p : Bool):energy (quickClassCatalogue 13) (classSize 13) (twiceSignedRow p prefixX13)=prefixU13 p:=by
  rw [class_energy_ordered,cover]
  cases p
  · simp only [List.map_append,List.sum_append,energy00_false,energy01_false,energy02_false,energy03_false,energy04_false,energy05_false,energy06_false,ThirteenPacked.energy07_false,ThirteenPacked.energy08_false,ThirteenPacked.energy09_false,ThirteenPacked.energy10_false,ThirteenPacked.energy11_false,ThirteenPacked.energy12_false,ThirteenPacked.energy13_false,ThirteenPacked.energy14_false,ThirteenPacked.energy15_false,ThirteenPacked.energy16_false,ThirteenPacked.energy17_false,ThirteenPacked.energy18_false,ThirteenPacked.energy19_false,ThirteenPacked.energy20_false,ThirteenPacked.energy21_false,ThirteenPacked.energy22_false,ThirteenPacked.energy23_false,ThirteenPacked.energy24_false,ThirteenPacked.energy25_false,ThirteenPacked.energy26_false,ThirteenPacked.energy27_false,ThirteenPacked.energy28_false,ThirteenPacked.energy29_false,ThirteenPacked.energy30_false,ThirteenPacked.energy31_false,ThirteenPacked.energy32_false,ThirteenPacked.energy33_false,ThirteenPacked.energy34_false,ThirteenPacked.energy35_false,prefixU13]
    decide
  · simp only [List.map_append,List.sum_append,energy00_true,energy01_true,energy02_true,energy03_true,energy04_true,energy05_true,energy06_true,ThirteenPacked.energy07_true,ThirteenPacked.energy08_true,ThirteenPacked.energy09_true,ThirteenPacked.energy10_true,ThirteenPacked.energy11_true,ThirteenPacked.energy12_true,ThirteenPacked.energy13_true,ThirteenPacked.energy14_true,ThirteenPacked.energy15_true,ThirteenPacked.energy16_true,ThirteenPacked.energy17_true,ThirteenPacked.energy18_true,ThirteenPacked.energy19_true,ThirteenPacked.energy20_true,ThirteenPacked.energy21_true,ThirteenPacked.energy22_true,ThirteenPacked.energy23_true,ThirteenPacked.energy24_true,ThirteenPacked.energy25_true,ThirteenPacked.energy26_true,ThirteenPacked.energy27_true,ThirteenPacked.energy28_true,ThirteenPacked.energy29_true,ThirteenPacked.energy30_true,ThirteenPacked.energy31_true,ThirteenPacked.energy32_true,ThirteenPacked.energy33_true,ThirteenPacked.energy34_true,ThirteenPacked.energy35_true,prefixU13]
    decide
theorem degree_thirteen_optimal (a:Tableau 13 (finiteSource 3)):OptimalSplitSource a:=by
  apply complete_row_prefix_certificate a (by decide) (finiteSource_self_conjugate 3)
    (N:=13) (by decide) (fastSmallChar 3) (fastSmallChar_correct 3) prefixX13 prefixU13
    prefixOrder13 prefixLimit13 _ energy_all orderValid13 target_all
  intro u hu
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [finiteSource13_rows]
  exact of_decide_eq_true (List.all_eq_true.mp source_all v hv)
#print axioms degree_thirteen_optimal
end
end KiwiLean.S0047.Thirteen
