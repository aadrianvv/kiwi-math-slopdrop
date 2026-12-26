import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows263 : List (List ℕ) := [[13,5,2,2,1,1,1,1],[13,5,2,2,2,1,1],[13,5,2,2,2,2],[13,5,3,1,1,1,1,1],[13,5,3,2,1,1,1],[13,5,3,2,2,1],[13,5,3,3,1,1],[13,5,3,3,2]]
theorem norm263 : (rows263.map (sourceTerm 26 X)).sum = (4894648502562222243840000 : ℤ) := by decide +kernel
theorem pos263 : (rows263.map (finiteEnergyTerm 26 X true)).sum = (918194695853890676981760000 : ℤ) := by decide +kernel
theorem neg263 : (rows263.map (finiteEnergyTerm 26 X false)).sum = (208953233961494304522240000 : ℤ) := by decide +kernel
def rows264 : List (List ℕ) := [[13,5,4,1,1,1,1],[13,5,4,2,1,1],[13,5,4,2,2],[13,5,4,3,1],[13,5,4,4],[13,5,5,1,1,1],[13,5,5,2,1],[13,5,5,3]]
theorem norm264 : (rows264.map (sourceTerm 26 X)).sum = (2481793606932957757440000 : ℤ) := by decide +kernel
theorem pos264 : (rows264.map (finiteEnergyTerm 26 X true)).sum = (83140085832254084874240000 : ℤ) := by decide +kernel
theorem neg264 : (rows264.map (finiteEnergyTerm 26 X false)).sum = (102994434687717746933760000 : ℤ) := by decide +kernel
def rows265 : List (List ℕ) := [[13,6,1,1,1,1,1,1,1],[13,6,2,1,1,1,1,1],[13,6,2,2,1,1,1],[13,6,2,2,2,1],[13,6,3,1,1,1,1],[13,6,3,2,1,1],[13,6,3,2,2],[13,6,3,3,1]]
theorem norm265 : (rows265.map (sourceTerm 26 X)).sum = (4825709791258528972800000 : ℤ) := by decide +kernel
theorem pos265 : (rows265.map (finiteEnergyTerm 26 X true)).sum = (403291461126605635584000000 : ℤ) := by decide +kernel
theorem neg265 : (rows265.map (finiteEnergyTerm 26 X false)).sum = (943770957747560880537600000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
