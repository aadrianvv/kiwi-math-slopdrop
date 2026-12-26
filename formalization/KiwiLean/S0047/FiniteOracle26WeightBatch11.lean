import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows110 : List (List ℕ) := [[7,6,3,1,1,1,1,1,1,1,1,1,1],[7,6,3,2,1,1,1,1,1,1,1,1],[7,6,3,2,2,1,1,1,1,1,1],[7,6,3,2,2,2,1,1,1,1],[7,6,3,2,2,2,2,1,1],[7,6,3,2,2,2,2,2],[7,6,3,3,1,1,1,1,1,1,1],[7,6,3,3,2,1,1,1,1,1]]
theorem norm110 : (rows110.map (sourceTerm 26 X)).sum = (1711499256324329472000000 : ℤ) := by decide +kernel
theorem pos110 : (rows110.map (finiteEnergyTerm 26 X true)).sum = (2939489494170160413081600000 : ℤ) := by decide +kernel
theorem neg110 : (rows110.map (finiteEnergyTerm 26 X false)).sum = (3266070224992525452902400000 : ℤ) := by decide +kernel
def rows111 : List (List ℕ) := [[7,6,3,3,2,2,1,1,1],[7,6,3,3,2,2,2,1],[7,6,3,3,3,1,1,1,1],[7,6,3,3,3,2,1,1],[7,6,3,3,3,2,2],[7,6,3,3,3,3,1],[7,6,4,1,1,1,1,1,1,1,1,1],[7,6,4,2,1,1,1,1,1,1,1]]
theorem norm111 : (rows111.map (sourceTerm 26 X)).sum = (1193524643730811392000000 : ℤ) := by decide +kernel
theorem pos111 : (rows111.map (finiteEnergyTerm 26 X true)).sum = (35909158877214046283059200000 : ℤ) := by decide +kernel
theorem neg111 : (rows111.map (finiteEnergyTerm 26 X false)).sum = (35243093536760687613235200000 : ℤ) := by decide +kernel
def rows112 : List (List ℕ) := [[7,6,4,2,2,1,1,1,1,1],[7,6,4,2,2,2,1,1,1],[7,6,4,2,2,2,2,1],[7,6,4,3,1,1,1,1,1,1],[7,6,4,3,2,1,1,1,1],[7,6,4,3,2,2,1,1],[7,6,4,3,2,2,2],[7,6,4,3,3,1,1,1]]
theorem norm112 : (rows112.map (sourceTerm 26 X)).sum = (1795407174410359910400000 : ℤ) := by decide +kernel
theorem pos112 : (rows112.map (finiteEnergyTerm 26 X true)).sum = (2611327214197343164723200000 : ℤ) := by decide +kernel
theorem neg112 : (rows112.map (finiteEnergyTerm 26 X false)).sum = (1974582809055485159731200000 : ℤ) := by decide +kernel
def rows113 : List (List ℕ) := [[7,6,4,3,3,2,1],[7,6,4,3,3,3],[7,6,4,4,1,1,1,1,1],[7,6,4,4,2,1,1,1],[7,6,4,4,2,2,1],[7,6,4,4,3,1,1],[7,6,4,4,3,2],[7,6,4,4,4,1]]
theorem norm113 : (rows113.map (sourceTerm 26 X)).sum = (1200272205733945344000000 : ℤ) := by decide +kernel
theorem pos113 : (rows113.map (finiteEnergyTerm 26 X true)).sum = (1436819184768422994739200000 : ℤ) := by decide +kernel
theorem neg113 : (rows113.map (finiteEnergyTerm 26 X false)).sum = (1657669270623468938035200000 : ℤ) := by decide +kernel
def rows114 : List (List ℕ) := [[7,6,5,1,1,1,1,1,1,1,1],[7,6,5,2,1,1,1,1,1,1],[7,6,5,2,2,1,1,1,1],[7,6,5,2,2,2,1,1],[7,6,5,2,2,2,2],[7,6,5,3,1,1,1,1,1],[7,6,5,3,2,1,1,1],[7,6,5,3,2,2,1]]
theorem norm114 : (rows114.map (sourceTerm 26 X)).sum = (426763450927625011200000 : ℤ) := by decide +kernel
theorem pos114 : (rows114.map (finiteEnergyTerm 26 X true)).sum = (1641678977571524488396800000 : ℤ) := by decide +kernel
theorem neg114 : (rows114.map (finiteEnergyTerm 26 X false)).sum = (1846525434016784493772800000 : ℤ) := by decide +kernel
def rows115 : List (List ℕ) := [[7,6,5,3,3,1,1],[7,6,5,3,3,2],[7,6,5,4,1,1,1,1],[7,6,5,4,2,1,1],[7,6,5,4,2,2],[7,6,5,4,3,1],[7,6,5,4,4],[7,6,5,5,1,1,1]]
theorem norm115 : (rows115.map (sourceTerm 26 X)).sum = (3734180195616718848000000 : ℤ) := by decide +kernel
theorem pos115 : (rows115.map (finiteEnergyTerm 26 X true)).sum = (244508784665846154854400000 : ℤ) := by decide +kernel
theorem neg115 : (rows115.map (finiteEnergyTerm 26 X false)).sum = (247069365371411904921600000 : ℤ) := by decide +kernel
def rows116 : List (List ℕ) := [[7,6,5,5,2,1],[7,6,5,5,3],[7,6,6,1,1,1,1,1,1,1],[7,6,6,2,1,1,1,1,1],[7,6,6,2,2,1,1,1],[7,6,6,2,2,2,1],[7,6,6,3,1,1,1,1],[7,6,6,3,2,1,1]]
theorem norm116 : (rows116.map (sourceTerm 26 X)).sum = (447085520019416678400000 : ℤ) := by decide +kernel
theorem pos116 : (rows116.map (finiteEnergyTerm 26 X true)).sum = (796345679948221218816000000 : ℤ) := by decide +kernel
theorem neg116 : (rows116.map (finiteEnergyTerm 26 X false)).sum = (637345811374043214643200000 : ℤ) := by decide +kernel
def rows117 : List (List ℕ) := [[7,6,6,3,2,2],[7,6,6,3,3,1],[7,6,6,4,1,1,1],[7,6,6,4,2,1],[7,6,6,4,3],[7,6,6,5,1,1],[7,6,6,5,2],[7,6,6,6,1]]
theorem norm117 : (rows117.map (sourceTerm 26 X)).sum = (4125380025633708441600000 : ℤ) := by decide +kernel
theorem pos117 : (rows117.map (finiteEnergyTerm 26 X true)).sum = (774753481538192572416000000 : ℤ) := by decide +kernel
theorem neg117 : (rows117.map (finiteEnergyTerm 26 X false)).sum = (802066342397560573132800000 : ℤ) := by decide +kernel
def rows118 : List (List ℕ) := [[7,7,1,1,1,1,1,1,1,1,1,1,1,1],[7,7,2,1,1,1,1,1,1,1,1,1,1],[7,7,2,2,1,1,1,1,1,1,1,1],[7,7,2,2,2,1,1,1,1,1,1],[7,7,2,2,2,2,1,1,1,1],[7,7,2,2,2,2,2,1,1],[7,7,2,2,2,2,2,2],[7,7,3,1,1,1,1,1,1,1,1,1]]
theorem norm118 : (rows118.map (sourceTerm 26 X)).sum = (3511907564925247488000000 : ℤ) := by decide +kernel
theorem pos118 : (rows118.map (finiteEnergyTerm 26 X true)).sum = (483473232413489746067447808000000 : ℤ) := by decide +kernel
theorem neg118 : (rows118.map (finiteEnergyTerm 26 X false)).sum = (483684960430581214026129408000000 : ℤ) := by decide +kernel
def rows119 : List (List ℕ) := [[7,7,3,2,1,1,1,1,1,1,1],[7,7,3,2,2,1,1,1,1,1],[7,7,3,2,2,2,1,1,1],[7,7,3,2,2,2,2,1],[7,7,3,3,1,1,1,1,1,1],[7,7,3,3,2,1,1,1,1],[7,7,3,3,2,2,1,1],[7,7,3,3,2,2,2]]
theorem norm119 : (rows119.map (sourceTerm 26 X)).sum = (1441596776198971392000000 : ℤ) := by decide +kernel
theorem pos119 : (rows119.map (finiteEnergyTerm 26 X true)).sum = (879151760850681077760000000 : ℤ) := by decide +kernel
theorem neg119 : (rows119.map (finiteEnergyTerm 26 X false)).sum = (242562946550307102720000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
