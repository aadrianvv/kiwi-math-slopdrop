import KiwiLean.S0047.FiniteAtlas27Data
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows114 : List (List ℕ) := [[7,7,7,3,1,1,1],[7,7,7,3,2,1],[7,7,7,3,3],[7,7,7,4,1,1],[7,7,7,4,2],[7,7,7,5,1],[7,7,7,6],[8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,2,2,1,1,1,1,1,1,1],[8,2,2,2,2,2,2,2,1,1,1,1,1],[8,2,2,2,2,2,2,2,2,1,1,1]]
theorem src114 : rows114.all sourceCheck = true := by decide +kernel
theorem norm114 : (rows114.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos114 : (rows114.map (finiteEnergyTerm 27 X true)).sum = (841058459233300261055631009761280000 : ℤ) := by decide +kernel
theorem neg114 : (rows114.map (finiteEnergyTerm 27 X false)).sum = (841058459233300261055631009761280000 : ℤ) := by decide +kernel

def rows115 : List (List ℕ) := [[8,2,2,2,2,2,2,2,2,2,1],[8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,2,2,1,1,1,1,1,1,1,1],[8,3,2,2,2,2,2,1,1,1,1,1,1],[8,3,2,2,2,2,2,2,1,1,1,1],[8,3,2,2,2,2,2,2,2,1,1],[8,3,2,2,2,2,2,2,2,2],[8,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[8,3,3,2,2,1,1,1,1,1,1,1,1,1],[8,3,3,2,2,2,1,1,1,1,1,1,1],[8,3,3,2,2,2,2,1,1,1,1,1],[8,3,3,2,2,2,2,2,1,1,1]]
theorem src115 : rows115.all sourceCheck = true := by decide +kernel
theorem norm115 : (rows115.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos115 : (rows115.map (finiteEnergyTerm 27 X true)).sum = (132538979796311235946562576676864000 : ℤ) := by decide +kernel
theorem neg115 : (rows115.map (finiteEnergyTerm 27 X false)).sum = (132538979796311235946562576676864000 : ℤ) := by decide +kernel

def rows116 : List (List ℕ) := [[8,3,3,2,2,2,2,2,2,1],[8,3,3,3,1,1,1,1,1,1,1,1,1,1],[8,3,3,3,2,1,1,1,1,1,1,1,1],[8,3,3,3,2,2,1,1,1,1,1,1],[8,3,3,3,2,2,2,1,1,1,1],[8,3,3,3,2,2,2,2,1,1],[8,3,3,3,2,2,2,2,2],[8,3,3,3,3,1,1,1,1,1,1,1],[8,3,3,3,3,2,1,1,1,1,1],[8,3,3,3,3,2,2,1,1,1],[8,3,3,3,3,2,2,2,1],[8,3,3,3,3,3,1,1,1,1],[8,3,3,3,3,3,2,1,1],[8,3,3,3,3,3,2,2],[8,3,3,3,3,3,3,1],[8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src116 : rows116.all sourceCheck = true := by decide +kernel
theorem norm116 : (rows116.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos116 : (rows116.map (finiteEnergyTerm 27 X true)).sum = (2216604537808726876599140352000 : ℤ) := by decide +kernel
theorem neg116 : (rows116.map (finiteEnergyTerm 27 X false)).sum = (2216604537808726876599140352000 : ℤ) := by decide +kernel

def rows117 : List (List ℕ) := [[8,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,4,2,2,1,1,1,1,1,1,1,1,1,1,1],[8,4,2,2,2,1,1,1,1,1,1,1,1,1],[8,4,2,2,2,2,1,1,1,1,1,1,1],[8,4,2,2,2,2,2,1,1,1,1,1],[8,4,2,2,2,2,2,2,1,1,1],[8,4,2,2,2,2,2,2,2,1],[8,4,3,1,1,1,1,1,1,1,1,1,1,1,1],[8,4,3,2,1,1,1,1,1,1,1,1,1,1],[8,4,3,2,2,1,1,1,1,1,1,1,1],[8,4,3,2,2,2,1,1,1,1,1,1],[8,4,3,2,2,2,2,1,1,1,1],[8,4,3,2,2,2,2,2,1,1],[8,4,3,2,2,2,2,2,2],[8,4,3,3,1,1,1,1,1,1,1,1,1],[8,4,3,3,2,1,1,1,1,1,1,1]]
theorem src117 : rows117.all sourceCheck = true := by decide +kernel
theorem norm117 : (rows117.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos117 : (rows117.map (finiteEnergyTerm 27 X true)).sum = (2337500840969280177236554629120000 : ℤ) := by decide +kernel
theorem neg117 : (rows117.map (finiteEnergyTerm 27 X false)).sum = (2337500840969280177236554629120000 : ℤ) := by decide +kernel

def rows118 : List (List ℕ) := [[8,4,3,3,2,2,1,1,1,1,1],[8,4,3,3,2,2,2,1,1,1],[8,4,3,3,2,2,2,2,1],[8,4,3,3,3,1,1,1,1,1,1],[8,4,3,3,3,2,1,1,1,1],[8,4,3,3,3,2,2,1,1],[8,4,3,3,3,2,2,2],[8,4,3,3,3,3,1,1,1],[8,4,3,3,3,3,2,1],[8,4,3,3,3,3,3],[8,4,4,1,1,1,1,1,1,1,1,1,1,1],[8,4,4,2,1,1,1,1,1,1,1,1,1],[8,4,4,2,2,1,1,1,1,1,1,1],[8,4,4,2,2,2,1,1,1,1,1],[8,4,4,2,2,2,2,1,1,1],[8,4,4,2,2,2,2,2,1]]
theorem src118 : rows118.all sourceCheck = true := by decide +kernel
theorem norm118 : (rows118.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos118 : (rows118.map (finiteEnergyTerm 27 X true)).sum = (175660425810627187152695132160000 : ℤ) := by decide +kernel
theorem neg118 : (rows118.map (finiteEnergyTerm 27 X false)).sum = (175660425810627187152695132160000 : ℤ) := by decide +kernel

def rows119 : List (List ℕ) := [[8,4,4,3,1,1,1,1,1,1,1,1],[8,4,4,3,2,1,1,1,1,1,1],[8,4,4,3,2,2,1,1,1,1],[8,4,4,3,2,2,2,1,1],[8,4,4,3,2,2,2,2],[8,4,4,3,3,1,1,1,1,1],[8,4,4,3,3,2,1,1,1],[8,4,4,3,3,2,2,1],[8,4,4,3,3,3,1,1],[8,4,4,3,3,3,2],[8,4,4,4,1,1,1,1,1,1,1],[8,4,4,4,2,1,1,1,1,1],[8,4,4,4,2,2,1,1,1],[8,4,4,4,2,2,2,1],[8,4,4,4,3,1,1,1,1],[8,4,4,4,3,2,1,1]]
theorem src119 : rows119.all sourceCheck = true := by decide +kernel
theorem norm119 : (rows119.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos119 : (rows119.map (finiteEnergyTerm 27 X true)).sum = (102481641469975721361408000000 : ℤ) := by decide +kernel
theorem neg119 : (rows119.map (finiteEnergyTerm 27 X false)).sum = (102481641469975721361408000000 : ℤ) := by decide +kernel

def rows120 : List (List ℕ) := [[8,4,4,4,3,2,2],[8,4,4,4,3,3,1],[8,4,4,4,4,1,1,1],[8,4,4,4,4,2,1],[8,4,4,4,4,3],[8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,5,2,1,1,1,1,1,1,1,1,1,1,1,1],[8,5,2,2,1,1,1,1,1,1,1,1,1,1],[8,5,2,2,2,1,1,1,1,1,1,1,1],[8,5,2,2,2,2,1,1,1,1,1,1],[8,5,2,2,2,2,2,1,1,1,1],[8,5,2,2,2,2,2,2,1,1],[8,5,2,2,2,2,2,2,2],[8,5,3,1,1,1,1,1,1,1,1,1,1,1],[8,5,3,2,1,1,1,1,1,1,1,1,1],[8,5,3,2,2,1,1,1,1,1,1,1]]
theorem src120 : rows120.all sourceCheck = true := by decide +kernel
theorem norm120 : (rows120.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos120 : (rows120.map (finiteEnergyTerm 27 X true)).sum = (19159285744970795478810083328000 : ℤ) := by decide +kernel
theorem neg120 : (rows120.map (finiteEnergyTerm 27 X false)).sum = (19159285744970795478810083328000 : ℤ) := by decide +kernel

def rows121 : List (List ℕ) := [[8,5,3,2,2,2,1,1,1,1,1],[8,5,3,2,2,2,2,1,1,1],[8,5,3,2,2,2,2,2,1],[8,5,3,3,1,1,1,1,1,1,1,1],[8,5,3,3,2,1,1,1,1,1,1],[8,5,3,3,2,2,1,1,1,1],[8,5,3,3,2,2,2,1,1],[8,5,3,3,2,2,2,2],[8,5,3,3,3,1,1,1,1,1],[8,5,3,3,3,2,1,1,1],[8,5,3,3,3,2,2,1],[8,5,3,3,3,3,1,1],[8,5,3,3,3,3,2],[8,5,4,1,1,1,1,1,1,1,1,1,1],[8,5,4,2,1,1,1,1,1,1,1,1],[8,5,4,2,2,1,1,1,1,1,1]]
theorem src121 : rows121.all sourceCheck = true := by decide +kernel
theorem norm121 : (rows121.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos121 : (rows121.map (finiteEnergyTerm 27 X true)).sum = (1422027604101799349975384064000 : ℤ) := by decide +kernel
theorem neg121 : (rows121.map (finiteEnergyTerm 27 X false)).sum = (1422027604101799349975384064000 : ℤ) := by decide +kernel

def rows122 : List (List ℕ) := [[8,5,4,2,2,2,1,1,1,1],[8,5,4,2,2,2,2,1,1],[8,5,4,2,2,2,2,2],[8,5,4,3,1,1,1,1,1,1,1],[8,5,4,3,2,1,1,1,1,1],[8,5,4,3,2,2,1,1,1],[8,5,4,3,2,2,2,1],[8,5,4,3,3,1,1,1,1],[8,5,4,3,3,2,1,1],[8,5,4,3,3,2,2],[8,5,4,3,3,3,1],[8,5,4,4,1,1,1,1,1,1],[8,5,4,4,2,1,1,1,1],[8,5,4,4,2,2,1,1],[8,5,4,4,2,2,2],[8,5,4,4,3,1,1,1]]
theorem src122 : rows122.all sourceCheck = true := by decide +kernel
theorem norm122 : (rows122.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos122 : (rows122.map (finiteEnergyTerm 27 X true)).sum = (113689111174684091974287360000 : ℤ) := by decide +kernel
theorem neg122 : (rows122.map (finiteEnergyTerm 27 X false)).sum = (113689111174684091974287360000 : ℤ) := by decide +kernel

#print axioms neg122
end
end KiwiLean.S0047.FiniteAtlas27
