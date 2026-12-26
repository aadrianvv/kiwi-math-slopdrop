import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows240 : List (List ℕ) := [[11,10,2,2,1],[11,10,3,1,1],[11,10,3,2],[11,10,4,1],[11,10,5],[11,11,1,1,1,1],[11,11,2,1,1],[11,11,2,2]]
theorem norm240 : (rows240.map (sourceTerm 26 X)).sum = (4443983042717417472000000 : ℤ) := by decide +kernel
theorem pos240 : (rows240.map (finiteEnergyTerm 26 X true)).sum = (46661821948532883456000000 : ℤ) := by decide +kernel
theorem neg240 : (rows240.map (finiteEnergyTerm 26 X false)).sum = (117765550632011563008000000 : ℤ) := by decide +kernel
def rows241 : List (List ℕ) := [[11,11,3,1],[11,11,4],[12,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[12,2,1,1,1,1,1,1,1,1,1,1,1,1],[12,2,2,1,1,1,1,1,1,1,1,1,1],[12,2,2,2,1,1,1,1,1,1,1,1],[12,2,2,2,2,1,1,1,1,1,1],[12,2,2,2,2,2,1,1,1,1]]
theorem norm241 : (rows241.map (sourceTerm 26 X)).sum = (2221991521358708736000000 : ℤ) := by decide +kernel
theorem pos241 : (rows241.map (finiteEnergyTerm 26 X true)).sum = (182405572255899997175808000000 : ℤ) := by decide +kernel
theorem neg241 : (rows241.map (finiteEnergyTerm 26 X false)).sum = (182387796323729127505920000000 : ℤ) := by decide +kernel
def rows242 : List (List ℕ) := [[12,2,2,2,2,2,2,1,1],[12,2,2,2,2,2,2,2],[12,3,1,1,1,1,1,1,1,1,1,1,1],[12,3,2,1,1,1,1,1,1,1,1,1],[12,3,2,2,1,1,1,1,1,1,1],[12,3,2,2,2,1,1,1,1,1],[12,3,2,2,2,2,1,1,1],[12,3,2,2,2,2,2,1]]
theorem norm242 : (rows242.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos242 : (rows242.map (finiteEnergyTerm 26 X true)).sum = (207132798957259663611002880000 : ℤ) := by decide +kernel
theorem neg242 : (rows242.map (finiteEnergyTerm 26 X false)).sum = (207132798957259663611002880000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
