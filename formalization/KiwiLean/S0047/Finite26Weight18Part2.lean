import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows186 : List (List ℕ) := [[9,7,5,4,1],[9,7,5,5],[9,7,6,1,1,1,1],[9,7,6,2,1,1],[9,7,6,2,2],[9,7,6,3,1],[9,7,6,4],[9,7,7,1,1,1]]
theorem norm186 : (rows186.map (sourceTerm 26 X)).sum = (1219324145507500032000000 : ℤ) := by decide +kernel
theorem pos186 : (rows186.map (finiteEnergyTerm 26 X true)).sum = (23776820837396250624000000 : ℤ) := by decide +kernel
theorem neg186 : (rows186.map (finiteEnergyTerm 26 X false)).sum = (43286007165516251136000000 : ℤ) := by decide +kernel
def rows187 : List (List ℕ) := [[9,7,7,2,1],[9,7,7,3],[9,8,1,1,1,1,1,1,1,1,1],[9,8,2,1,1,1,1,1,1,1],[9,8,2,2,1,1,1,1,1],[9,8,2,2,2,1,1,1],[9,8,2,2,2,2,1],[9,8,3,1,1,1,1,1,1]]
theorem norm187 : (rows187.map (sourceTerm 26 X)).sum = (1809934278487695360000000 : ℤ) := by decide +kernel
theorem pos187 : (rows187.map (finiteEnergyTerm 26 X true)).sum = (451167398115900770304000000 : ℤ) := by decide +kernel
theorem neg187 : (rows187.map (finiteEnergyTerm 26 X false)).sum = (590322766221944211456000000 : ℤ) := by decide +kernel
def rows188 : List (List ℕ) := [[9,8,3,2,1,1,1,1],[9,8,3,2,2,1,1],[9,8,3,2,2,2],[9,8,3,3,1,1,1],[9,8,3,3,2,1],[9,8,3,3,3],[9,8,4,1,1,1,1,1],[9,8,4,2,1,1,1]]
theorem norm188 : (rows188.map (sourceTerm 26 X)).sum = (3967566457842763776000000 : ℤ) := by decide +kernel
theorem pos188 : (rows188.map (finiteEnergyTerm 26 X true)).sum = (601747579439485839360000000 : ℤ) := by decide +kernel
theorem neg188 : (rows188.map (finiteEnergyTerm 26 X false)).sum = (218994109388772157440000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
