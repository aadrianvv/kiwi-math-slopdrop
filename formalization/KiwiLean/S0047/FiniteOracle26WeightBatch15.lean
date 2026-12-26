import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows150 : List (List ℕ) := [[8,6,6,2,2,2],[8,6,6,3,1,1,1],[8,6,6,3,2,1],[8,6,6,3,3],[8,6,6,4,1,1],[8,6,6,4,2],[8,6,6,5,1],[8,6,6,6]]
theorem norm150 : (rows150.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos150 : (rows150.map (finiteEnergyTerm 26 X true)).sum = (3467746438659465958195200000 : ℤ) := by decide +kernel
theorem neg150 : (rows150.map (finiteEnergyTerm 26 X false)).sum = (3467746438659465958195200000 : ℤ) := by decide +kernel
def rows151 : List (List ℕ) := [[8,7,1,1,1,1,1,1,1,1,1,1,1],[8,7,2,1,1,1,1,1,1,1,1,1],[8,7,2,2,1,1,1,1,1,1,1],[8,7,2,2,2,1,1,1,1,1],[8,7,2,2,2,2,1,1,1],[8,7,2,2,2,2,2,1],[8,7,3,1,1,1,1,1,1,1,1],[8,7,3,2,1,1,1,1,1,1]]
theorem norm151 : (rows151.map (sourceTerm 26 X)).sum = (4978906927488958464000000 : ℤ) := by decide +kernel
theorem pos151 : (rows151.map (finiteEnergyTerm 26 X true)).sum = (3730927394432713944268800000 : ℤ) := by decide +kernel
theorem neg151 : (rows151.map (finiteEnergyTerm 26 X false)).sum = (11853658410421843324108800000 : ℤ) := by decide +kernel
def rows152 : List (List ℕ) := [[8,7,3,2,2,1,1,1,1],[8,7,3,2,2,2,1,1],[8,7,3,2,2,2,2],[8,7,3,3,1,1,1,1,1],[8,7,3,3,2,1,1,1],[8,7,3,3,2,2,1],[8,7,3,3,3,1,1],[8,7,3,3,3,2]]
theorem norm152 : (rows152.map (sourceTerm 26 X)).sum = (622363365936119808000000 : ℤ) := by decide +kernel
theorem pos152 : (rows152.map (finiteEnergyTerm 26 X true)).sum = (1617131188237958391398400000 : ℤ) := by decide +kernel
theorem neg152 : (rows152.map (finiteEnergyTerm 26 X false)).sum = (1941115774733847045734400000 : ℤ) := by decide +kernel
def rows153 : List (List ℕ) := [[8,7,4,1,1,1,1,1,1,1],[8,7,4,2,1,1,1,1,1],[8,7,4,2,2,1,1,1],[8,7,4,2,2,2,1],[8,7,4,3,1,1,1,1],[8,7,4,3,2,1,1],[8,7,4,3,2,2],[8,7,4,3,3,1]]
theorem norm153 : (rows153.map (sourceTerm 26 X)).sum = (2880653293761468825600000 : ℤ) := by decide +kernel
theorem pos153 : (rows153.map (finiteEnergyTerm 26 X true)).sum = (3176983354611383731814400000 : ℤ) := by decide +kernel
theorem neg153 : (rows153.map (finiteEnergyTerm 26 X false)).sum = (2502910483871200026624000000 : ℤ) := by decide +kernel
def rows154 : List (List ℕ) := [[8,7,4,4,1,1,1],[8,7,4,4,2,1],[8,7,4,4,3],[8,7,5,1,1,1,1,1,1],[8,7,5,2,1,1,1,1],[8,7,5,2,2,1,1],[8,7,5,2,2,2],[8,7,5,3,1,1,1]]
theorem norm154 : (rows154.map (sourceTerm 26 X)).sum = (1200272205733945344000000 : ℤ) := by decide +kernel
theorem pos154 : (rows154.map (finiteEnergyTerm 26 X true)).sum = (262619558614587241267200000 : ℤ) := by decide +kernel
theorem neg154 : (rows154.map (finiteEnergyTerm 26 X false)).sum = (118586893926513799987200000 : ℤ) := by decide +kernel
def rows155 : List (List ℕ) := [[8,7,5,3,2,1],[8,7,5,3,3],[8,7,5,4,1,1],[8,7,5,4,2],[8,7,5,5,1],[8,7,6,1,1,1,1,1],[8,7,6,2,1,1,1],[8,7,6,2,2,1]]
theorem norm155 : (rows155.map (sourceTerm 26 X)).sum = (1360308499831804723200000 : ℤ) := by decide +kernel
theorem pos155 : (rows155.map (finiteEnergyTerm 26 X true)).sum = (62974281727507665715200000 : ℤ) := by decide +kernel
theorem neg155 : (rows155.map (finiteEnergyTerm 26 X false)).sum = (81538491842859353702400000 : ℤ) := by decide +kernel
def rows156 : List (List ℕ) := [[8,7,6,3,1,1],[8,7,6,3,2],[8,7,6,4,1],[8,7,6,5],[8,7,7,1,1,1,1],[8,7,7,2,1,1],[8,7,7,2,2],[8,7,7,3,1]]
theorem norm156 : (rows156.map (sourceTerm 26 X)).sum = (1760399235076453171200000 : ℤ) := by decide +kernel
theorem pos156 : (rows156.map (finiteEnergyTerm 26 X true)).sum = (100880021100972072960000000 : ℤ) := by decide +kernel
theorem neg156 : (rows156.map (finiteEnergyTerm 26 X false)).sum = (45827535931308446515200000 : ℤ) := by decide +kernel
def rows157 : List (List ℕ) := [[8,7,7,4],[8,8,1,1,1,1,1,1,1,1,1,1],[8,8,2,1,1,1,1,1,1,1,1],[8,8,2,2,1,1,1,1,1,1],[8,8,2,2,2,1,1,1,1],[8,8,2,2,2,2,1,1],[8,8,2,2,2,2,2],[8,8,3,1,1,1,1,1,1,1]]
theorem norm157 : (rows157.map (sourceTerm 26 X)).sum = (3591036621451411292160000 : ℤ) := by decide +kernel
theorem pos157 : (rows157.map (finiteEnergyTerm 26 X true)).sum = (614401567544488417835581440000 : ℤ) := by decide +kernel
theorem neg157 : (rows157.map (finiteEnergyTerm 26 X false)).sum = (646425299433266100001013760000 : ℤ) := by decide +kernel
def rows158 : List (List ℕ) := [[8,8,3,2,1,1,1,1,1],[8,8,3,2,2,1,1,1],[8,8,3,2,2,2,1],[8,8,3,3,1,1,1,1],[8,8,3,3,2,1,1],[8,8,3,3,2,2],[8,8,3,3,3,1],[8,8,4,1,1,1,1,1,1]]
theorem norm158 : (rows158.map (sourceTerm 26 X)).sum = (3578589354132688896000000 : ℤ) := by decide +kernel
theorem pos158 : (rows158.map (finiteEnergyTerm 26 X true)).sum = (1105161747061064749056000000 : ℤ) := by decide +kernel
theorem neg158 : (rows158.map (finiteEnergyTerm 26 X false)).sum = (2210479084963613528064000000 : ℤ) := by decide +kernel
def rows159 : List (List ℕ) := [[8,8,4,2,1,1,1,1],[8,8,4,2,2,1,1],[8,8,4,2,2,2],[8,8,4,3,1,1,1],[8,8,4,3,2,1],[8,8,4,3,3],[8,8,4,4,1,1],[8,8,4,4,2]]
theorem norm159 : (rows159.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos159 : (rows159.map (finiteEnergyTerm 26 X true)).sum = (3150714540051606528000000000 : ℤ) := by decide +kernel
theorem neg159 : (rows159.map (finiteEnergyTerm 26 X false)).sum = (3150714540051606528000000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
