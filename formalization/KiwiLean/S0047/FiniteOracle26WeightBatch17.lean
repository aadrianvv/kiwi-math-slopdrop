import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows170 : List (List ℕ) := [[9,4,4,3,3,1,1,1],[9,4,4,3,3,2,1],[9,4,4,3,3,3],[9,4,4,4,1,1,1,1,1],[9,4,4,4,2,1,1,1],[9,4,4,4,2,2,1],[9,4,4,4,3,1,1],[9,4,4,4,3,2]]
theorem norm170 : (rows170.map (sourceTerm 26 X)).sum = (2294964911889441792000000 : ℤ) := by decide +kernel
theorem pos170 : (rows170.map (finiteEnergyTerm 26 X true)).sum = (5941897543143990844416000000 : ℤ) := by decide +kernel
theorem neg170 : (rows170.map (finiteEnergyTerm 26 X false)).sum = (5384571148948195556352000000 : ℤ) := by decide +kernel
def rows171 : List (List ℕ) := [[9,4,4,4,4,1],[9,5,1,1,1,1,1,1,1,1,1,1,1,1],[9,5,2,1,1,1,1,1,1,1,1,1,1],[9,5,2,2,1,1,1,1,1,1,1,1],[9,5,2,2,2,1,1,1,1,1,1],[9,5,2,2,2,2,1,1,1,1],[9,5,2,2,2,2,2,1,1],[9,5,2,2,2,2,2,2]]
theorem norm171 : (rows171.map (sourceTerm 26 X)).sum = (262559545004300544000000 : ℤ) := by decide +kernel
theorem pos171 : (rows171.map (finiteEnergyTerm 26 X true)).sum = (2573346100587149631744000000 : ℤ) := by decide +kernel
theorem neg171 : (rows171.map (finiteEnergyTerm 26 X false)).sum = (3234996153997987002624000000 : ℤ) := by decide +kernel
def rows172 : List (List ℕ) := [[9,5,3,1,1,1,1,1,1,1,1,1],[9,5,3,2,1,1,1,1,1,1,1],[9,5,3,2,2,1,1,1,1,1],[9,5,3,2,2,2,1,1,1],[9,5,3,2,2,2,2,1],[9,5,3,3,1,1,1,1,1,1],[9,5,3,3,2,1,1,1,1],[9,5,3,3,2,2,1,1]]
theorem norm172 : (rows172.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos172 : (rows172.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg172 : (rows172.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows173 : List (List ℕ) := [[9,5,3,3,2,2,2],[9,5,3,3,3,1,1,1],[9,5,3,3,3,2,1],[9,5,3,3,3,3],[9,5,4,1,1,1,1,1,1,1,1],[9,5,4,2,1,1,1,1,1,1],[9,5,4,2,2,1,1,1,1],[9,5,4,2,2,2,1,1]]
theorem norm173 : (rows173.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos173 : (rows173.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg173 : (rows173.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows174 : List (List ℕ) := [[9,5,4,2,2,2,2],[9,5,4,3,1,1,1,1,1],[9,5,4,3,2,1,1,1],[9,5,4,3,2,2,1],[9,5,4,3,3,1,1],[9,5,4,3,3,2],[9,5,4,4,1,1,1,1],[9,5,4,4,2,1,1]]
theorem norm174 : (rows174.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos174 : (rows174.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg174 : (rows174.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows175 : List (List ℕ) := [[9,5,4,4,2,2],[9,5,4,4,3,1],[9,5,4,4,4],[9,5,5,1,1,1,1,1,1,1],[9,5,5,2,1,1,1,1,1],[9,5,5,2,2,1,1,1],[9,5,5,2,2,2,1],[9,5,5,3,1,1,1,1]]
theorem norm175 : (rows175.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos175 : (rows175.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg175 : (rows175.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows176 : List (List ℕ) := [[9,5,5,3,2,1,1],[9,5,5,3,2,2],[9,5,5,3,3,1],[9,5,5,4,1,1,1],[9,5,5,4,2,1],[9,5,5,4,3],[9,5,5,5,1,1],[9,5,5,5,2]]
theorem norm176 : (rows176.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos176 : (rows176.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg176 : (rows176.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows177 : List (List ℕ) := [[9,6,1,1,1,1,1,1,1,1,1,1,1],[9,6,2,1,1,1,1,1,1,1,1,1],[9,6,2,2,1,1,1,1,1,1,1],[9,6,2,2,2,1,1,1,1,1],[9,6,2,2,2,2,1,1,1],[9,6,2,2,2,2,2,1],[9,6,3,1,1,1,1,1,1,1,1],[9,6,3,2,1,1,1,1,1,1]]
theorem norm177 : (rows177.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos177 : (rows177.map (finiteEnergyTerm 26 X true)).sum = (522118409494266224640000000 : ℤ) := by decide +kernel
theorem neg177 : (rows177.map (finiteEnergyTerm 26 X false)).sum = (522118409494266224640000000 : ℤ) := by decide +kernel
def rows178 : List (List ℕ) := [[9,6,3,2,2,1,1,1,1],[9,6,3,2,2,2,1,1],[9,6,3,2,2,2,2],[9,6,3,3,1,1,1,1,1],[9,6,3,3,2,1,1,1],[9,6,3,3,2,2,1],[9,6,3,3,3,1,1],[9,6,3,3,3,2]]
theorem norm178 : (rows178.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos178 : (rows178.map (finiteEnergyTerm 26 X true)).sum = (13233001068216747417600000000 : ℤ) := by decide +kernel
theorem neg178 : (rows178.map (finiteEnergyTerm 26 X false)).sum = (13233001068216747417600000000 : ℤ) := by decide +kernel
def rows179 : List (List ℕ) := [[9,6,4,1,1,1,1,1,1,1],[9,6,4,2,1,1,1,1,1],[9,6,4,2,2,1,1,1],[9,6,4,2,2,2,1],[9,6,4,3,1,1,1,1],[9,6,4,3,2,1,1],[9,6,4,3,2,2],[9,6,4,3,3,1]]
theorem norm179 : (rows179.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos179 : (rows179.map (finiteEnergyTerm 26 X true)).sum = (336076217605504696320000000 : ℤ) := by decide +kernel
theorem neg179 : (rows179.map (finiteEnergyTerm 26 X false)).sum = (336076217605504696320000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
