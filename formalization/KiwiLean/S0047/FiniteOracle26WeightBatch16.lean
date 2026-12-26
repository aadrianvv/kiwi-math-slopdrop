import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows160 : List (List ℕ) := [[8,8,5,1,1,1,1,1],[8,8,5,2,1,1,1],[8,8,5,2,2,1],[8,8,5,3,1,1],[8,8,5,3,2],[8,8,5,4,1],[8,8,5,5],[8,8,6,1,1,1,1]]
theorem norm160 : (rows160.map (sourceTerm 26 X)).sum = (4032914611266056355840000 : ℤ) := by decide +kernel
theorem pos160 : (rows160.map (finiteEnergyTerm 26 X true)).sum = (255585963488986321551360000 : ℤ) := by decide +kernel
theorem neg160 : (rows160.map (finiteEnergyTerm 26 X false)).sum = (62006062148215616471040000 : ℤ) := by decide +kernel
def rows161 : List (List ℕ) := [[8,8,6,2,1,1],[8,8,6,2,2],[8,8,6,3,1],[8,8,6,4],[8,8,7,1,1,1],[8,8,7,2,1],[8,8,7,3],[8,8,8,1,1]]
theorem norm161 : (rows161.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos161 : (rows161.map (finiteEnergyTerm 26 X true)).sum = (214248588723509243904000000 : ℤ) := by decide +kernel
theorem neg161 : (rows161.map (finiteEnergyTerm 26 X false)).sum = (214248588723509243904000000 : ℤ) := by decide +kernel
def rows162 : List (List ℕ) := [[8,8,8,2],[9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,2,2,1,1,1,1,1,1,1,1,1],[9,2,2,2,2,2,1,1,1,1,1,1,1],[9,2,2,2,2,2,2,1,1,1,1,1]]
theorem norm162 : (rows162.map (sourceTerm 26 X)).sum = (2395332034315300080000000 : ℤ) := by decide +kernel
theorem pos162 : (rows162.map (finiteEnergyTerm 26 X true)).sum = (320169201156908127379465110000000000 : ℤ) := by decide +kernel
theorem neg162 : (rows162.map (finiteEnergyTerm 26 X false)).sum = (320157107125466869429361190000000000 : ℤ) := by decide +kernel
def rows163 : List (List ℕ) := [[9,2,2,2,2,2,2,2,1,1,1],[9,2,2,2,2,2,2,2,2,1],[9,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[9,3,2,2,1,1,1,1,1,1,1,1,1,1],[9,3,2,2,2,1,1,1,1,1,1,1,1],[9,3,2,2,2,2,1,1,1,1,1,1],[9,3,2,2,2,2,2,1,1,1,1]]
theorem norm163 : (rows163.map (sourceTerm 26 X)).sum = (3438408562692863760000000 : ℤ) := by decide +kernel
theorem pos163 : (rows163.map (finiteEnergyTerm 26 X true)).sum = (707603409715256650301706000000000 : ℤ) := by decide +kernel
theorem neg163 : (rows163.map (finiteEnergyTerm 26 X false)).sum = (698598067913151691703418000000000 : ℤ) := by decide +kernel
def rows164 : List (List ℕ) := [[9,3,2,2,2,2,2,2,1,1],[9,3,2,2,2,2,2,2,2],[9,3,3,1,1,1,1,1,1,1,1,1,1,1],[9,3,3,2,1,1,1,1,1,1,1,1,1],[9,3,3,2,2,1,1,1,1,1,1,1],[9,3,3,2,2,2,1,1,1,1,1],[9,3,3,2,2,2,2,1,1,1],[9,3,3,2,2,2,2,2,1]]
theorem norm164 : (rows164.map (sourceTerm 26 X)).sum = (1312797725021502720000000 : ℤ) := by decide +kernel
theorem pos164 : (rows164.map (finiteEnergyTerm 26 X true)).sum = (495224810384540011776000000000 : ℤ) := by decide +kernel
theorem neg164 : (rows164.map (finiteEnergyTerm 26 X false)).sum = (261284255785708227072000000000 : ℤ) := by decide +kernel
def rows165 : List (List ℕ) := [[9,3,3,3,1,1,1,1,1,1,1,1],[9,3,3,3,2,1,1,1,1,1,1],[9,3,3,3,2,2,1,1,1,1],[9,3,3,3,2,2,2,1,1],[9,3,3,3,2,2,2,2],[9,3,3,3,3,1,1,1,1,1],[9,3,3,3,3,2,1,1,1],[9,3,3,3,3,2,2,1]]
theorem norm165 : (rows165.map (sourceTerm 26 X)).sum = (4801088822935781376000000 : ℤ) := by decide +kernel
theorem pos165 : (rows165.map (finiteEnergyTerm 26 X true)).sum = (583305085816700801089536000000 : ℤ) := by decide +kernel
theorem neg165 : (rows165.map (finiteEnergyTerm 26 X false)).sum = (593675437674242088861696000000 : ℤ) := by decide +kernel
def rows166 : List (List ℕ) := [[9,3,3,3,3,3,1,1],[9,3,3,3,3,3,2],[9,4,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,4,2,1,1,1,1,1,1,1,1,1,1,1],[9,4,2,2,1,1,1,1,1,1,1,1,1],[9,4,2,2,2,1,1,1,1,1,1,1],[9,4,2,2,2,2,1,1,1,1,1],[9,4,2,2,2,2,2,1,1,1]]
theorem norm166 : (rows166.map (sourceTerm 26 X)).sum = (1194715389966658560000000 : ℤ) := by decide +kernel
theorem pos166 : (rows166.map (finiteEnergyTerm 26 X true)).sum = (1461951402849902332368000000000 : ℤ) := by decide +kernel
theorem neg166 : (rows166.map (finiteEnergyTerm 26 X false)).sum = (1580228226456601529808000000000 : ℤ) := by decide +kernel
def rows167 : List (List ℕ) := [[9,4,2,2,2,2,2,2,1],[9,4,3,1,1,1,1,1,1,1,1,1,1],[9,4,3,2,1,1,1,1,1,1,1,1],[9,4,3,2,2,1,1,1,1,1,1],[9,4,3,2,2,2,1,1,1,1],[9,4,3,2,2,2,2,1,1],[9,4,3,2,2,2,2,2],[9,4,3,3,1,1,1,1,1,1,1]]
theorem norm167 : (rows167.map (sourceTerm 26 X)).sum = (1967112781619521536000000 : ℤ) := by decide +kernel
theorem pos167 : (rows167.map (finiteEnergyTerm 26 X true)).sum = (173206199606844497917824000000 : ℤ) := by decide +kernel
theorem neg167 : (rows167.map (finiteEnergyTerm 26 X false)).sum = (162583790586099081623424000000 : ℤ) := by decide +kernel
def rows168 : List (List ℕ) := [[9,4,3,3,2,1,1,1,1,1],[9,4,3,3,2,2,1,1,1],[9,4,3,3,2,2,2,1],[9,4,3,3,3,1,1,1,1],[9,4,3,3,3,2,1,1],[9,4,3,3,3,2,2],[9,4,3,3,3,3,1],[9,4,4,1,1,1,1,1,1,1,1,1]]
theorem norm168 : (rows168.map (sourceTerm 26 X)).sum = (2492926473599033472000000 : ℤ) := by decide +kernel
theorem pos168 : (rows168.map (finiteEnergyTerm 26 X true)).sum = (578845857856584269952000000 : ℤ) := by decide +kernel
theorem neg168 : (rows168.map (finiteEnergyTerm 26 X false)).sum = (219114275529739734144000000 : ℤ) := by decide +kernel
def rows169 : List (List ℕ) := [[9,4,4,2,1,1,1,1,1,1,1],[9,4,4,2,2,1,1,1,1,1],[9,4,4,2,2,2,1,1,1],[9,4,4,2,2,2,2,1],[9,4,4,3,1,1,1,1,1,1],[9,4,4,3,2,1,1,1,1],[9,4,4,3,2,2,1,1],[9,4,4,3,2,2,2]]
theorem norm169 : (rows169.map (sourceTerm 26 X)).sum = (2027543153088765312000000 : ℤ) := by decide +kernel
theorem pos169 : (rows169.map (finiteEnergyTerm 26 X true)).sum = (1516837748578535230848000000 : ℤ) := by decide +kernel
theorem neg169 : (rows169.map (finiteEnergyTerm 26 X false)).sum = (1291036539874836763008000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
