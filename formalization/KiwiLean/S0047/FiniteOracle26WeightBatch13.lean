import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows130 : List (List ℕ) := [[8,3,3,3,3,2,1,1,1,1],[8,3,3,3,3,2,2,1,1],[8,3,3,3,3,2,2,2],[8,3,3,3,3,3,1,1,1],[8,3,3,3,3,3,2,1],[8,3,3,3,3,3,3],[8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,4,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm130 : (rows130.map (sourceTerm 26 X)).sum = (2995642334705856675840000 : ℤ) := by decide +kernel
theorem pos130 : (rows130.map (finiteEnergyTerm 26 X true)).sum = (38960831791681549008578041282560000 : ℤ) := by decide +kernel
theorem neg130 : (rows130.map (finiteEnergyTerm 26 X false)).sum = (38962387930586587337986891776000000 : ℤ) := by decide +kernel
def rows131 : List (List ℕ) := [[8,4,2,2,1,1,1,1,1,1,1,1,1,1],[8,4,2,2,2,1,1,1,1,1,1,1,1],[8,4,2,2,2,2,1,1,1,1,1,1],[8,4,2,2,2,2,2,1,1,1,1],[8,4,2,2,2,2,2,2,1,1],[8,4,2,2,2,2,2,2,2],[8,4,3,1,1,1,1,1,1,1,1,1,1,1],[8,4,3,2,1,1,1,1,1,1,1,1,1]]
theorem norm131 : (rows131.map (sourceTerm 26 X)).sum = (2812786050523672903680000 : ℤ) := by decide +kernel
theorem pos131 : (rows131.map (finiteEnergyTerm 26 X true)).sum = (48491679138864791485986570240000 : ℤ) := by decide +kernel
theorem neg131 : (rows131.map (finiteEnergyTerm 26 X false)).sum = (48995340460611704977935237120000 : ℤ) := by decide +kernel
def rows132 : List (List ℕ) := [[8,4,3,2,2,1,1,1,1,1,1,1],[8,4,3,2,2,2,1,1,1,1,1],[8,4,3,2,2,2,2,1,1,1],[8,4,3,2,2,2,2,2,1],[8,4,3,3,1,1,1,1,1,1,1,1],[8,4,3,3,2,1,1,1,1,1,1],[8,4,3,3,2,2,1,1,1,1],[8,4,3,3,2,2,2,1,1]]
theorem norm132 : (rows132.map (sourceTerm 26 X)).sum = (2071580918044513075200000 : ℤ) := by decide +kernel
theorem pos132 : (rows132.map (finiteEnergyTerm 26 X true)).sum = (8934865197193860148224000000 : ℤ) := by decide +kernel
theorem neg132 : (rows132.map (finiteEnergyTerm 26 X false)).sum = (8190305229808797045350400000 : ℤ) := by decide +kernel
def rows133 : List (List ℕ) := [[8,4,3,3,2,2,2,2],[8,4,3,3,3,1,1,1,1,1],[8,4,3,3,3,2,1,1,1],[8,4,3,3,3,2,2,1],[8,4,3,3,3,3,1,1],[8,4,3,3,3,3,2],[8,4,4,1,1,1,1,1,1,1,1,1,1],[8,4,4,2,1,1,1,1,1,1,1,1]]
theorem norm133 : (rows133.map (sourceTerm 26 X)).sum = (840190544013761740800000 : ℤ) := by decide +kernel
theorem pos133 : (rows133.map (finiteEnergyTerm 26 X true)).sum = (775314719930688537600000000 : ℤ) := by decide +kernel
theorem neg133 : (rows133.map (finiteEnergyTerm 26 X false)).sum = (1690437813203159103283200000 : ℤ) := by decide +kernel
def rows134 : List (List ℕ) := [[8,4,4,2,2,1,1,1,1,1,1],[8,4,4,2,2,2,1,1,1,1],[8,4,4,2,2,2,2,1,1],[8,4,4,2,2,2,2,2],[8,4,4,3,1,1,1,1,1,1,1],[8,4,4,3,2,1,1,1,1,1],[8,4,4,3,2,2,1,1,1],[8,4,4,3,2,2,2,1]]
theorem norm134 : (rows134.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos134 : (rows134.map (finiteEnergyTerm 26 X true)).sum = (143476218493495184218521600000 : ℤ) := by decide +kernel
theorem neg134 : (rows134.map (finiteEnergyTerm 26 X false)).sum = (143476218493495184218521600000 : ℤ) := by decide +kernel
def rows135 : List (List ℕ) := [[8,4,4,3,3,1,1,1,1],[8,4,4,3,3,2,1,1],[8,4,4,3,3,2,2],[8,4,4,3,3,3,1],[8,4,4,4,1,1,1,1,1,1],[8,4,4,4,2,1,1,1,1],[8,4,4,4,2,2,1,1],[8,4,4,4,2,2,2]]
theorem norm135 : (rows135.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos135 : (rows135.map (finiteEnergyTerm 26 X true)).sum = (1452596096094903631872000000 : ℤ) := by decide +kernel
theorem neg135 : (rows135.map (finiteEnergyTerm 26 X false)).sum = (1452596096094903631872000000 : ℤ) := by decide +kernel
def rows136 : List (List ℕ) := [[8,4,4,4,3,1,1,1],[8,4,4,4,3,2,1],[8,4,4,4,3,3],[8,4,4,4,4,1,1],[8,4,4,4,4,2],[8,5,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,5,2,1,1,1,1,1,1,1,1,1,1,1],[8,5,2,2,1,1,1,1,1,1,1,1,1]]
theorem norm136 : (rows136.map (sourceTerm 26 X)).sum = (307342428437934489600000 : ℤ) := by decide +kernel
theorem pos136 : (rows136.map (finiteEnergyTerm 26 X true)).sum = (764975318930772953510707200000 : ℤ) := by decide +kernel
theorem neg136 : (rows136.map (finiteEnergyTerm 26 X false)).sum = (735249159252255929676595200000 : ℤ) := by decide +kernel
def rows137 : List (List ℕ) := [[8,5,2,2,2,1,1,1,1,1,1,1],[8,5,2,2,2,2,1,1,1,1,1],[8,5,2,2,2,2,2,1,1,1],[8,5,2,2,2,2,2,2,1],[8,5,3,1,1,1,1,1,1,1,1,1,1],[8,5,3,2,1,1,1,1,1,1,1,1],[8,5,3,2,2,1,1,1,1,1,1],[8,5,3,2,2,2,1,1,1,1]]
theorem norm137 : (rows137.map (sourceTerm 26 X)).sum = (3474121217707697356800000 : ℤ) := by decide +kernel
theorem pos137 : (rows137.map (finiteEnergyTerm 26 X true)).sum = (722037743200445247783567360000 : ℤ) := by decide +kernel
theorem neg137 : (rows137.map (finiteEnergyTerm 26 X false)).sum = (515557956337622489583452160000 : ℤ) := by decide +kernel
def rows138 : List (List ℕ) := [[8,5,3,2,2,2,2,1,1],[8,5,3,2,2,2,2,2],[8,5,3,3,1,1,1,1,1,1,1],[8,5,3,3,2,1,1,1,1,1],[8,5,3,3,2,2,1,1,1],[8,5,3,3,2,2,2,1],[8,5,3,3,3,1,1,1,1],[8,5,3,3,3,2,1,1]]
theorem norm138 : (rows138.map (sourceTerm 26 X)).sum = (2091140909545362554880000 : ℤ) := by decide +kernel
theorem pos138 : (rows138.map (finiteEnergyTerm 26 X true)).sum = (4448028753619141353062400000 : ℤ) := by decide +kernel
theorem neg138 : (rows138.map (finiteEnergyTerm 26 X false)).sum = (1998257178086749120020480000 : ℤ) := by decide +kernel
def rows139 : List (List ℕ) := [[8,5,3,3,3,2,2],[8,5,3,3,3,3,1],[8,5,4,1,1,1,1,1,1,1,1,1],[8,5,4,2,1,1,1,1,1,1,1],[8,5,4,2,2,1,1,1,1,1],[8,5,4,2,2,2,1,1,1],[8,5,4,2,2,2,2,1],[8,5,4,3,1,1,1,1,1,1]]
theorem norm139 : (rows139.map (sourceTerm 26 X)).sum = (3088700476088686018560000 : ℤ) := by decide +kernel
theorem pos139 : (rows139.map (finiteEnergyTerm 26 X true)).sum = (192885830601447209696870400000 : ℤ) := by decide +kernel
theorem neg139 : (rows139.map (finiteEnergyTerm 26 X false)).sum = (195406210189935577488015360000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
