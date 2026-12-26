import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows30 : List (List ℕ) := [[5,3,3,3,2,2,2,2,2,1,1],[5,3,3,3,2,2,2,2,2,2],[5,3,3,3,3,1,1,1,1,1,1,1,1,1],[5,3,3,3,3,2,1,1,1,1,1,1,1],[5,3,3,3,3,2,2,1,1,1,1,1],[5,3,3,3,3,2,2,2,1,1,1],[5,3,3,3,3,2,2,2,2,1],[5,3,3,3,3,3,1,1,1,1,1,1]]
theorem norm30 : (rows30.map (sourceTerm 26 X)).sum = (2364925222399582402560000 : ℤ) := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 26 X true)).sum = (465538662461973973176944640000 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 26 X false)).sum = (393355864365724011657185280000 : ℤ) := by decide +kernel
def rows31 : List (List ℕ) := [[5,3,3,3,3,3,2,1,1,1,1],[5,3,3,3,3,3,2,2,1,1],[5,3,3,3,3,3,2,2,2],[5,3,3,3,3,3,3,1,1,1],[5,3,3,3,3,3,3,2,1],[5,3,3,3,3,3,3,3],[5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm31 : (rows31.map (sourceTerm 26 X)).sum = (628109618604564096000000 : ℤ) := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 26 X true)).sum = (4259286630137095533312336000000 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 26 X false)).sum = (4310685392751802056008016000000 : ℤ) := by decide +kernel
def rows32 : List (List ℕ) := [[5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,2,1,1,1,1,1,1,1],[5,4,2,2,2,2,2,2,1,1,1,1,1],[5,4,2,2,2,2,2,2,2,1,1,1],[5,4,2,2,2,2,2,2,2,2,1],[5,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm32 : (rows32.map (sourceTerm 26 X)).sum = (1629574111137080908800000 : ℤ) := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 26 X true)).sum = (52426947932841664225175932800000 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 26 X false)).sum = (66621842100134548605550972800000 : ℤ) := by decide +kernel
def rows33 : List (List ℕ) := [[5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,2,1,1,1,1,1,1,1,1],[5,4,3,2,2,2,2,1,1,1,1,1,1],[5,4,3,2,2,2,2,2,1,1,1,1],[5,4,3,2,2,2,2,2,2,1,1],[5,4,3,2,2,2,2,2,2,2],[5,4,3,3,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm33 : (rows33.map (sourceTerm 26 X)).sum = (1559424363725782794240000 : ℤ) := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 26 X true)).sum = (165576145035152940297883914240000 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 26 X false)).sum = (164604187017729934397890007040000 : ℤ) := by decide +kernel
def rows34 : List (List ℕ) := [[5,4,3,3,2,1,1,1,1,1,1,1,1,1],[5,4,3,3,2,2,1,1,1,1,1,1,1],[5,4,3,3,2,2,2,1,1,1,1,1],[5,4,3,3,2,2,2,2,1,1,1],[5,4,3,3,2,2,2,2,2,1],[5,4,3,3,3,1,1,1,1,1,1,1,1],[5,4,3,3,3,2,1,1,1,1,1,1],[5,4,3,3,3,2,2,1,1,1,1]]
theorem norm34 : (rows34.map (sourceTerm 26 X)).sum = (1338303509393349058560000 : ℤ) := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 26 X true)).sum = (9051992815731726765864960000 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 26 X false)).sum = (9076782437687485183703040000 : ℤ) := by decide +kernel
def rows35 : List (List ℕ) := [[5,4,3,3,3,2,2,2,1,1],[5,4,3,3,3,2,2,2,2],[5,4,3,3,3,3,1,1,1,1,1],[5,4,3,3,3,3,2,1,1,1],[5,4,3,3,3,3,2,2,1],[5,4,3,3,3,3,3,1,1],[5,4,3,3,3,3,3,2],[5,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm35 : (rows35.map (sourceTerm 26 X)).sum = (2025958197682414195200000 : ℤ) := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 26 X true)).sum = (138291043663540850664057315840000 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 26 X false)).sum = (138460350286995510894950269440000 : ℤ) := by decide +kernel
def rows36 : List (List ℕ) := [[5,4,4,2,1,1,1,1,1,1,1,1,1,1,1],[5,4,4,2,2,1,1,1,1,1,1,1,1,1],[5,4,4,2,2,2,1,1,1,1,1,1,1],[5,4,4,2,2,2,2,1,1,1,1,1],[5,4,4,2,2,2,2,2,1,1,1],[5,4,4,2,2,2,2,2,2,1],[5,4,4,3,1,1,1,1,1,1,1,1,1,1],[5,4,4,3,2,1,1,1,1,1,1,1,1]]
theorem norm36 : (rows36.map (sourceTerm 26 X)).sum = (120735714583723599360000 : ℤ) := by decide +kernel
theorem pos36 : (rows36.map (finiteEnergyTerm 26 X true)).sum = (7391424792837414909332712960000 : ℤ) := by decide +kernel
theorem neg36 : (rows36.map (finiteEnergyTerm 26 X false)).sum = (7448451795801389543681871360000 : ℤ) := by decide +kernel
def rows37 : List (List ℕ) := [[5,4,4,3,2,2,1,1,1,1,1,1],[5,4,4,3,2,2,2,1,1,1,1],[5,4,4,3,2,2,2,2,1,1],[5,4,4,3,2,2,2,2,2],[5,4,4,3,3,1,1,1,1,1,1,1],[5,4,4,3,3,2,1,1,1,1,1],[5,4,4,3,3,2,2,1,1,1],[5,4,4,3,3,2,2,2,1]]
theorem norm37 : (rows37.map (sourceTerm 26 X)).sum = (1824913866134652733440000 : ℤ) := by decide +kernel
theorem pos37 : (rows37.map (finiteEnergyTerm 26 X true)).sum = (13492915013234242723737600000 : ℤ) := by decide +kernel
theorem neg37 : (rows37.map (finiteEnergyTerm 26 X false)).sum = (8236802997104722667827200000 : ℤ) := by decide +kernel
def rows38 : List (List ℕ) := [[5,4,4,3,3,3,1,1,1,1],[5,4,4,3,3,3,2,1,1],[5,4,4,3,3,3,2,2],[5,4,4,3,3,3,3,1],[5,4,4,4,1,1,1,1,1,1,1,1,1],[5,4,4,4,2,1,1,1,1,1,1,1],[5,4,4,4,2,2,1,1,1,1,1],[5,4,4,4,2,2,2,1,1,1]]
theorem norm38 : (rows38.map (sourceTerm 26 X)).sum = (1868423733592508252160000 : ℤ) := by decide +kernel
theorem pos38 : (rows38.map (finiteEnergyTerm 26 X true)).sum = (197539487572137831796515840000 : ℤ) := by decide +kernel
theorem neg38 : (rows38.map (finiteEnergyTerm 26 X false)).sum = (172846527538014521023472640000 : ℤ) := by decide +kernel
def rows39 : List (List ℕ) := [[5,4,4,4,2,2,2,2,1],[5,4,4,4,3,1,1,1,1,1,1],[5,4,4,4,3,2,1,1,1,1],[5,4,4,4,3,2,2,1,1],[5,4,4,4,3,2,2,2],[5,4,4,4,3,3,1,1,1],[5,4,4,4,3,3,2,1],[5,4,4,4,3,3,3]]
theorem norm39 : (rows39.map (sourceTerm 26 X)).sum = (630142908010321305600000 : ℤ) := by decide +kernel
theorem pos39 : (rows39.map (finiteEnergyTerm 26 X true)).sum = (112670260863016961052748800000 : ℤ) := by decide +kernel
theorem neg39 : (rows39.map (finiteEnergyTerm 26 X false)).sum = (110628597841063520022604800000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
