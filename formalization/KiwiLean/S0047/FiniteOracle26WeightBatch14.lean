import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows140 : List (List ℕ) := [[8,5,4,3,2,1,1,1,1],[8,5,4,3,2,2,1,1],[8,5,4,3,2,2,2],[8,5,4,3,3,1,1,1],[8,5,4,3,3,2,1],[8,5,4,3,3,3],[8,5,4,4,1,1,1,1,1],[8,5,4,4,2,1,1,1]]
theorem norm140 : (rows140.map (sourceTerm 26 X)).sum = (1400317573356269568000000 : ℤ) := by decide +kernel
theorem pos140 : (rows140.map (finiteEnergyTerm 26 X true)).sum = (68405513458453768396800000 : ℤ) := by decide +kernel
theorem neg140 : (rows140.map (finiteEnergyTerm 26 X false)).sum = (142342281331664801587200000 : ℤ) := by decide +kernel
def rows141 : List (List ℕ) := [[8,5,4,4,2,2,1],[8,5,4,4,3,1,1],[8,5,4,4,3,2],[8,5,4,4,4,1],[8,5,5,1,1,1,1,1,1,1,1],[8,5,5,2,1,1,1,1,1,1],[8,5,5,2,2,1,1,1,1],[8,5,5,2,2,2,1,1]]
theorem norm141 : (rows141.map (sourceTerm 26 X)).sum = (448101623474006261760000 : ℤ) := by decide +kernel
theorem pos141 : (rows141.map (finiteEnergyTerm 26 X true)).sum = (671760346290469637160960000 : ℤ) := by decide +kernel
theorem neg141 : (rows141.map (finiteEnergyTerm 26 X false)).sum = (420823437145026130575360000 : ℤ) := by decide +kernel
def rows142 : List (List ℕ) := [[8,5,5,2,2,2,2],[8,5,5,3,1,1,1,1,1],[8,5,5,3,2,1,1,1],[8,5,5,3,2,2,1],[8,5,5,3,3,1,1],[8,5,5,3,3,2],[8,5,5,4,1,1,1,1],[8,5,5,4,2,1,1]]
theorem norm142 : (rows142.map (sourceTerm 26 X)).sum = (3752851096594802442240000 : ℤ) := by decide +kernel
theorem pos142 : (rows142.map (finiteEnergyTerm 26 X true)).sum = (350625517192676337131520000 : ℤ) := by decide +kernel
theorem neg142 : (rows142.map (finiteEnergyTerm 26 X false)).sum = (668777669859220782981120000 : ℤ) := by decide +kernel
def rows143 : List (List ℕ) := [[8,5,5,4,2,2],[8,5,5,4,3,1],[8,5,5,4,4],[8,5,5,5,1,1,1],[8,5,5,5,2,1],[8,5,5,5,3],[8,6,1,1,1,1,1,1,1,1,1,1,1,1],[8,6,2,1,1,1,1,1,1,1,1,1,1]]
theorem norm143 : (rows143.map (sourceTerm 26 X)).sum = (713616384136363868160000 : ℤ) := by decide +kernel
theorem pos143 : (rows143.map (finiteEnergyTerm 26 X true)).sum = (2494770849080823290446909440000 : ℤ) := by decide +kernel
theorem neg143 : (rows143.map (finiteEnergyTerm 26 X false)).sum = (2510687663165687342322585600000 : ℤ) := by decide +kernel
def rows144 : List (List ℕ) := [[8,6,2,2,1,1,1,1,1,1,1,1],[8,6,2,2,2,1,1,1,1,1,1],[8,6,2,2,2,2,1,1,1,1],[8,6,2,2,2,2,2,1,1],[8,6,2,2,2,2,2,2],[8,6,3,1,1,1,1,1,1,1,1,1],[8,6,3,2,1,1,1,1,1,1,1],[8,6,3,2,2,1,1,1,1,1]]
theorem norm144 : (rows144.map (sourceTerm 26 X)).sum = (2053799107589195366400000 : ℤ) := by decide +kernel
theorem pos144 : (rows144.map (finiteEnergyTerm 26 X true)).sum = (1156617221476645554187161600000 : ℤ) := by decide +kernel
theorem neg144 : (rows144.map (finiteEnergyTerm 26 X false)).sum = (1179574107792395286414643200000 : ℤ) := by decide +kernel
def rows145 : List (List ℕ) := [[8,6,3,2,2,2,1,1,1],[8,6,3,2,2,2,2,1],[8,6,3,3,1,1,1,1,1,1],[8,6,3,3,2,1,1,1,1],[8,6,3,3,2,2,1,1],[8,6,3,3,2,2,2],[8,6,3,3,3,1,1,1],[8,6,3,3,3,2,1]]
theorem norm145 : (rows145.map (sourceTerm 26 X)).sum = (1306963068465851596800000 : ℤ) := by decide +kernel
theorem pos145 : (rows145.map (finiteEnergyTerm 26 X true)).sum = (37540048026844065243340800000 : ℤ) := by decide +kernel
theorem neg145 : (rows145.map (finiteEnergyTerm 26 X false)).sum = (37916453390562230503219200000 : ℤ) := by decide +kernel
def rows146 : List (List ℕ) := [[8,6,3,3,3,3],[8,6,4,1,1,1,1,1,1,1,1],[8,6,4,2,1,1,1,1,1,1],[8,6,4,2,2,1,1,1,1],[8,6,4,2,2,2,1,1],[8,6,4,2,2,2,2],[8,6,4,3,1,1,1,1,1],[8,6,4,3,2,1,1,1]]
theorem norm146 : (rows146.map (sourceTerm 26 X)).sum = (2427217127150867251200000 : ℤ) := by decide +kernel
theorem pos146 : (rows146.map (finiteEnergyTerm 26 X true)).sum = (9635660794958925997670400000 : ℤ) := by decide +kernel
theorem neg146 : (rows146.map (finiteEnergyTerm 26 X false)).sum = (12536371970913993198796800000 : ℤ) := by decide +kernel
def rows147 : List (List ℕ) := [[8,6,4,3,2,2,1],[8,6,4,3,3,1,1],[8,6,4,3,3,2],[8,6,4,4,1,1,1,1],[8,6,4,4,2,1,1],[8,6,4,4,2,2],[8,6,4,4,3,1],[8,6,4,4,4]]
theorem norm147 : (rows147.map (sourceTerm 26 X)).sum = (933545048904179712000000 : ℤ) := by decide +kernel
theorem pos147 : (rows147.map (finiteEnergyTerm 26 X true)).sum = (220316631541386412032000000 : ℤ) := by decide +kernel
theorem neg147 : (rows147.map (finiteEnergyTerm 26 X false)).sum = (250190073106320162816000000 : ℤ) := by decide +kernel
def rows148 : List (List ℕ) := [[8,6,5,1,1,1,1,1,1,1],[8,6,5,2,1,1,1,1,1],[8,6,5,2,2,1,1,1],[8,6,5,2,2,2,1],[8,6,5,3,1,1,1,1],[8,6,5,3,2,1,1],[8,6,5,3,2,2],[8,6,5,3,3,1]]
theorem norm148 : (rows148.map (sourceTerm 26 X)).sum = (2232506302665138339840000 : ℤ) := by decide +kernel
theorem pos148 : (rows148.map (finiteEnergyTerm 26 X true)).sum = (606137463895642398720000000 : ℤ) := by decide +kernel
theorem neg148 : (rows148.map (finiteEnergyTerm 26 X false)).sum = (606329507448559829975040000 : ℤ) := by decide +kernel
def rows149 : List (List ℕ) := [[8,6,5,4,1,1,1],[8,6,5,4,2,1],[8,6,5,4,3],[8,6,5,5,1,1],[8,6,5,5,2],[8,6,6,1,1,1,1,1,1],[8,6,6,2,1,1,1,1],[8,6,6,2,2,1,1]]
theorem norm149 : (rows149.map (sourceTerm 26 X)).sum = (2184495414435780526080000 : ℤ) := by decide +kernel
theorem pos149 : (rows149.map (finiteEnergyTerm 26 X true)).sum = (389848412422385447731200000 : ℤ) := by decide +kernel
theorem neg149 : (rows149.map (finiteEnergyTerm 26 X false)).sum = (471851009518128593633280000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
