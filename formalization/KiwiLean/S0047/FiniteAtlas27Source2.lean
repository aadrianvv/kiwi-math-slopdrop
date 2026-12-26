import KiwiLean.S0047.FiniteAtlas27Tree9
import KiwiLean.S0047.FiniteEndpointFacts
import KiwiLean.S0047.FiniteAtlas27Data
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows15 : List (List ℕ) := [[3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src15 : rows15.all sourceCheck = true := by
  simp only [rows15,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass134206804,by decide +kernel⟩
theorem norm15 : (rows15.map (sourceTerm 27 X)).sum = (18875519142014414880000000 : ℤ) := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 27 X true)).sum = (2086457542921767141350765641900800000 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 27 X false)).sum = (3568727338744207697077132413100800000 : ℤ) := by decide +kernel

def rows16 : List (List ℕ) := [[3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,2,2,2,1,1,1,1]]
theorem src16 : rows16.all sourceCheck = true := by
  simp only [rows16,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass134042964,by decide +kernel,pass131421524⟩
theorem norm16 : (rows16.map (sourceTerm 27 X)).sum = (26176639637876671944000000 : ℤ) := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 27 X true)).sum = (28494039056219402976196643660904000000 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 27 X false)).sum = (30549656281866325918609118287464000000 : ℤ) := by decide +kernel

def rows17 : List (List ℕ) := [[3,2,2,2,2,2,2,2,2,2,2,2,1,1],[3,2,2,2,2,2,2,2,2,2,2,2,2]]
theorem src17 : rows17.all sourceCheck = true := by
  simp only [rows17,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass89478484⟩
theorem norm17 : (rows17.map (sourceTerm 27 X)).sum = (15794597629164954600000000 : ℤ) := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 27 X true)).sum = (8783938219621460478527625008328000000 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 27 X false)).sum = (10024267284307593588174688112328000000 : ℤ) := by decide +kernel

def rows18 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src18 : rows18.all sourceCheck = true := by decide +kernel
theorem norm18 : (rows18.map (sourceTerm 27 X)).sum = (1140727837667596738560000 : ℤ) := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 27 X true)).sum = (109900002638856438306864192146112552960000 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 27 X false)).sum = (109900004055138857474353652503622492160000 : ℤ) := by decide +kernel

def rows19 : List (List ℕ) := [[3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src19 : rows19.all sourceCheck = true := by decide +kernel
theorem norm19 : (rows19.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 27 X true)).sum = (239552845910195315097600000 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 27 X false)).sum = (239552845910195315097600000 : ℤ) := by decide +kernel

def rows20 : List (List ℕ) := [[3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src20 : rows20.all sourceCheck = true := by decide +kernel
theorem norm20 : (rows20.map (sourceTerm 27 X)).sum = (2964176997728732577792000 : ℤ) := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 27 X true)).sum = (41327310722695056406697146013048832000 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 27 X false)).sum = (41330990927236893131189623873462272000 : ℤ) := by decide +kernel

def rows21 : List (List ℕ) := [[3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src21 : rows21.all sourceCheck = true := by
  simp only [rows21,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134212260,by decide +kernel⟩
theorem norm21 : (rows21.map (sourceTerm 27 X)).sum = (190709917133282426880000 : ℤ) := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 27 X true)).sum = (430899651504548823401740615680000 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 27 X false)).sum = (667677517247720435969250017280000 : ℤ) := by decide +kernel

def rows22 : List (List ℕ) := [[3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,2,2,1,1,1,1,1],[3,3,2,2,2,2,2,2,2,2,2,1,1,1],[3,3,2,2,2,2,2,2,2,2,2,2,1]]
theorem src22 : rows22.all sourceCheck = true := by
  simp only [rows22,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass134130340,by decide +kernel,pass132819620,by decide +kernel,by decide +kernel⟩
theorem norm22 : (rows22.map (sourceTerm 27 X)).sum = (8377825905146041344000000 : ℤ) := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 27 X true)).sum = (132210461653234160839692521472000000 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 27 X false)).sum = (142612037864931569577482391552000000 : ℤ) := by decide +kernel

def rows23 : List (List ℕ) := [[3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src23 : rows23.all sourceCheck = true := by decide +kernel
theorem norm23 : (rows23.map (sourceTerm 27 X)).sum = (1458216124316686006272000 : ℤ) := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 27 X true)).sum = (202542871351341304178333240338003968000 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 27 X false)).sum = (202542940094495842341577747084326912000 : ℤ) := by decide +kernel

#print axioms neg23
end
end KiwiLean.S0047.FiniteAtlas27
