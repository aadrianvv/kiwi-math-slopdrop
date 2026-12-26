import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows220 : List (List ℕ) := [[10,10,6],[11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[11,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[11,2,2,1,1,1,1,1,1,1,1,1,1,1],[11,2,2,2,1,1,1,1,1,1,1,1,1],[11,2,2,2,2,1,1,1,1,1,1,1],[11,2,2,2,2,2,1,1,1,1,1],[11,2,2,2,2,2,2,1,1,1]]
theorem norm220 : (rows220.map (sourceTerm 26 X)).sum = (3107481594900170342400000 : ℤ) := by decide +kernel
theorem pos220 : (rows220.map (finiteEnergyTerm 26 X true)).sum = (102188425130577605741688035942400000 : ℤ) := by decide +kernel
theorem neg220 : (rows220.map (finiteEnergyTerm 26 X false)).sum = (102191479163489073629100546662400000 : ℤ) := by decide +kernel
def rows221 : List (List ℕ) := [[11,2,2,2,2,2,2,2,1],[11,3,1,1,1,1,1,1,1,1,1,1,1,1],[11,3,2,1,1,1,1,1,1,1,1,1,1],[11,3,2,2,1,1,1,1,1,1,1,1],[11,3,2,2,2,1,1,1,1,1,1],[11,3,2,2,2,2,1,1,1,1],[11,3,2,2,2,2,2,1,1],[11,3,2,2,2,2,2,2]]
theorem norm221 : (rows221.map (sourceTerm 26 X)).sum = (4197976838566989004800000 : ℤ) := by decide +kernel
theorem pos221 : (rows221.map (finiteEnergyTerm 26 X true)).sum = (17736111244063959216609484800000 : ℤ) := by decide +kernel
theorem neg221 : (rows221.map (finiteEnergyTerm 26 X false)).sum = (17817719913805701482862796800000 : ℤ) := by decide +kernel
def rows222 : List (List ℕ) := [[11,3,3,1,1,1,1,1,1,1,1,1],[11,3,3,2,1,1,1,1,1,1,1],[11,3,3,2,2,1,1,1,1,1],[11,3,3,2,2,2,1,1,1],[11,3,3,2,2,2,2,1],[11,3,3,3,1,1,1,1,1,1],[11,3,3,3,2,1,1,1,1],[11,3,3,3,2,2,1,1]]
theorem norm222 : (rows222.map (sourceTerm 26 X)).sum = (7208907611408120217600000 : ℤ) := by decide +kernel
theorem pos222 : (rows222.map (finiteEnergyTerm 26 X true)).sum = (2439832485115559654055936000000 : ℤ) := by decide +kernel
theorem neg222 : (rows222.map (finiteEnergyTerm 26 X false)).sum = (2420787176802641782982246400000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
