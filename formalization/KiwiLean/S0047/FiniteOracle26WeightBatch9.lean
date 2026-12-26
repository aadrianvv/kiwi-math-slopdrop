import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows90 : List (List ℕ) := [[7,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,2,1,1,1,1,1,1,1,1],[7,3,2,2,2,2,2,1,1,1,1,1,1],[7,3,2,2,2,2,2,2,1,1,1,1],[7,3,2,2,2,2,2,2,2,1,1],[7,3,2,2,2,2,2,2,2,2]]
theorem norm90 : (rows90.map (sourceTerm 26 X)).sum = (1288358560611221299200000 : ℤ) := by decide +kernel
theorem pos90 : (rows90.map (finiteEnergyTerm 26 X true)).sum = (5799654673780434448562380800000 : ℤ) := by decide +kernel
theorem neg90 : (rows90.map (finiteEnergyTerm 26 X false)).sum = (4111389615955490058090700800000 : ℤ) := by decide +kernel
def rows91 : List (List ℕ) := [[7,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[7,3,3,2,2,1,1,1,1,1,1,1,1,1],[7,3,3,2,2,2,1,1,1,1,1,1,1],[7,3,3,2,2,2,2,1,1,1,1,1],[7,3,3,2,2,2,2,2,1,1,1],[7,3,3,2,2,2,2,2,2,1],[7,3,3,3,1,1,1,1,1,1,1,1,1,1]]
theorem norm91 : (rows91.map (sourceTerm 26 X)).sum = (2143412183566170316800000 : ℤ) := by decide +kernel
theorem pos91 : (rows91.map (finiteEnergyTerm 26 X true)).sum = (337840911030686393768172134400000 : ℤ) := by decide +kernel
theorem neg91 : (rows91.map (finiteEnergyTerm 26 X false)).sum = (338082151920220838461569638400000 : ℤ) := by decide +kernel
def rows92 : List (List ℕ) := [[7,3,3,3,2,1,1,1,1,1,1,1,1],[7,3,3,3,2,2,1,1,1,1,1,1],[7,3,3,3,2,2,2,1,1,1,1],[7,3,3,3,2,2,2,2,1,1],[7,3,3,3,2,2,2,2,2],[7,3,3,3,3,1,1,1,1,1,1,1],[7,3,3,3,3,2,1,1,1,1,1],[7,3,3,3,3,2,2,1,1,1]]
theorem norm92 : (rows92.map (sourceTerm 26 X)).sum = (1554479519357282918400000 : ℤ) := by decide +kernel
theorem pos92 : (rows92.map (finiteEnergyTerm 26 X true)).sum = (15609737381912780269363200000 : ℤ) := by decide +kernel
theorem neg92 : (rows92.map (finiteEnergyTerm 26 X false)).sum = (18391545401741092662681600000 : ℤ) := by decide +kernel
def rows93 : List (List ℕ) := [[7,3,3,3,3,2,2,2,1],[7,3,3,3,3,3,1,1,1,1],[7,3,3,3,3,3,2,1,1],[7,3,3,3,3,3,2,2],[7,3,3,3,3,3,3,1],[7,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm93 : (rows93.map (sourceTerm 26 X)).sum = (2725243269298437888000000 : ℤ) := by decide +kernel
theorem pos93 : (rows93.map (finiteEnergyTerm 26 X true)).sum = (1131776314553624351373425664000000 : ℤ) := by decide +kernel
theorem neg93 : (rows93.map (finiteEnergyTerm 26 X false)).sum = (1134026025128359394082315264000000 : ℤ) := by decide +kernel
def rows94 : List (List ℕ) := [[7,4,2,2,2,1,1,1,1,1,1,1,1,1],[7,4,2,2,2,2,1,1,1,1,1,1,1],[7,4,2,2,2,2,2,1,1,1,1,1],[7,4,2,2,2,2,2,2,1,1,1],[7,4,2,2,2,2,2,2,2,1],[7,4,3,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,3,2,1,1,1,1,1,1,1,1,1,1],[7,4,3,2,2,1,1,1,1,1,1,1,1]]
theorem norm94 : (rows94.map (sourceTerm 26 X)).sum = (1846834181285225932800000 : ℤ) := by decide +kernel
theorem pos94 : (rows94.map (finiteEnergyTerm 26 X true)).sum = (26523195788667973688784691200000 : ℤ) := by decide +kernel
theorem neg94 : (rows94.map (finiteEnergyTerm 26 X false)).sum = (29405950860672028111640371200000 : ℤ) := by decide +kernel
def rows95 : List (List ℕ) := [[7,4,3,2,2,2,1,1,1,1,1,1],[7,4,3,2,2,2,2,1,1,1,1],[7,4,3,2,2,2,2,2,1,1],[7,4,3,2,2,2,2,2,2],[7,4,3,3,1,1,1,1,1,1,1,1,1],[7,4,3,3,2,1,1,1,1,1,1,1],[7,4,3,3,2,2,1,1,1,1,1],[7,4,3,3,2,2,2,1,1,1]]
theorem norm95 : (rows95.map (sourceTerm 26 X)).sum = (2361805467261662822400000 : ℤ) := by decide +kernel
theorem pos95 : (rows95.map (finiteEnergyTerm 26 X true)).sum = (22657223038653351538790400000 : ℤ) := by decide +kernel
theorem neg95 : (rows95.map (finiteEnergyTerm 26 X false)).sum = (32074093897511411973427200000 : ℤ) := by decide +kernel
def rows96 : List (List ℕ) := [[7,4,3,3,2,2,2,2,1],[7,4,3,3,3,1,1,1,1,1,1],[7,4,3,3,3,2,1,1,1,1],[7,4,3,3,3,2,2,1,1],[7,4,3,3,3,2,2,2],[7,4,3,3,3,3,1,1,1],[7,4,3,3,3,3,2,1],[7,4,3,3,3,3,3]]
theorem norm96 : (rows96.map (sourceTerm 26 X)).sum = (1022454101180768256000000 : ℤ) := by decide +kernel
theorem pos96 : (rows96.map (finiteEnergyTerm 26 X true)).sum = (419530143843347804467200000 : ℤ) := by decide +kernel
theorem neg96 : (rows96.map (finiteEnergyTerm 26 X false)).sum = (902128479600670421299200000 : ℤ) := by decide +kernel
def rows97 : List (List ℕ) := [[7,4,4,1,1,1,1,1,1,1,1,1,1,1],[7,4,4,2,1,1,1,1,1,1,1,1,1],[7,4,4,2,2,1,1,1,1,1,1,1],[7,4,4,2,2,2,1,1,1,1,1],[7,4,4,2,2,2,2,1,1,1],[7,4,4,2,2,2,2,2,1],[7,4,4,3,1,1,1,1,1,1,1,1],[7,4,4,3,2,1,1,1,1,1,1]]
theorem norm97 : (rows97.map (sourceTerm 26 X)).sum = (2037287426452114636800000 : ℤ) := by decide +kernel
theorem pos97 : (rows97.map (finiteEnergyTerm 26 X true)).sum = (245014143372587379164774400000 : ℤ) := by decide +kernel
theorem neg97 : (rows97.map (finiteEnergyTerm 26 X false)).sum = (188615829177319849559654400000 : ℤ) := by decide +kernel
def rows98 : List (List ℕ) := [[7,4,4,3,2,2,1,1,1,1],[7,4,4,3,2,2,2,1,1],[7,4,4,3,2,2,2,2],[7,4,4,3,3,1,1,1,1,1],[7,4,4,3,3,2,1,1,1],[7,4,4,3,3,2,2,1],[7,4,4,3,3,3,1,1],[7,4,4,3,3,3,2]]
theorem norm98 : (rows98.map (sourceTerm 26 X)).sum = (1069131353625977241600000 : ℤ) := by decide +kernel
theorem pos98 : (rows98.map (finiteEnergyTerm 26 X true)).sum = (2856183299848644743577600000 : ℤ) := by decide +kernel
theorem neg98 : (rows98.map (finiteEnergyTerm 26 X false)).sum = (2286560783722997259878400000 : ℤ) := by decide +kernel
def rows99 : List (List ℕ) := [[7,4,4,4,1,1,1,1,1,1,1],[7,4,4,4,2,1,1,1,1,1],[7,4,4,4,2,2,1,1,1],[7,4,4,4,2,2,2,1],[7,4,4,4,3,1,1,1,1],[7,4,4,4,3,2,1,1],[7,4,4,4,3,2,2],[7,4,4,4,3,3,1]]
theorem norm99 : (rows99.map (sourceTerm 26 X)).sum = (1260285816020642611200000 : ℤ) := by decide +kernel
theorem pos99 : (rows99.map (finiteEnergyTerm 26 X true)).sum = (24398107451202835032883200000 : ℤ) := by decide +kernel
theorem neg99 : (rows99.map (finiteEnergyTerm 26 X false)).sum = (16130632498107419503411200000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
