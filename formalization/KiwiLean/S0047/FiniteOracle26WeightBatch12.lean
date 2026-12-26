import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows120 : List (List ℕ) := [[7,7,3,3,3,1,1,1],[7,7,3,3,3,2,1],[7,7,3,3,3,3],[7,7,4,1,1,1,1,1,1,1,1],[7,7,4,2,1,1,1,1,1,1],[7,7,4,2,2,1,1,1,1],[7,7,4,2,2,2,1,1],[7,7,4,2,2,2,2]]
theorem norm120 : (rows120.map (sourceTerm 26 X)).sum = (2133817254638125056000000 : ℤ) := by decide +kernel
theorem pos120 : (rows120.map (finiteEnergyTerm 26 X true)).sum = (4448526326779560689664000000 : ℤ) := by decide +kernel
theorem neg120 : (rows120.map (finiteEnergyTerm 26 X false)).sum = (2391932934690243969024000000 : ℤ) := by decide +kernel
def rows121 : List (List ℕ) := [[7,7,4,3,1,1,1,1,1],[7,7,4,3,2,1,1,1],[7,7,4,3,2,2,1],[7,7,4,3,3,1,1],[7,7,4,3,3,2],[7,7,4,4,1,1,1,1],[7,7,4,4,2,1,1],[7,7,4,4,2,2]]
theorem norm121 : (rows121.map (sourceTerm 26 X)).sum = (2286232772826562560000000 : ℤ) := by decide +kernel
theorem pos121 : (rows121.map (finiteEnergyTerm 26 X true)).sum = (215134503922979536896000000 : ℤ) := by decide +kernel
theorem neg121 : (rows121.map (finiteEnergyTerm 26 X false)).sum = (112711275700349534208000000 : ℤ) := by decide +kernel
def rows122 : List (List ℕ) := [[7,7,4,4,3,1],[7,7,4,4,4],[7,7,5,1,1,1,1,1,1,1],[7,7,5,2,1,1,1,1,1],[7,7,5,2,2,1,1,1],[7,7,5,2,2,2,1],[7,7,5,3,1,1,1,1],[7,7,5,3,2,1,1]]
theorem norm122 : (rows122.map (sourceTerm 26 X)).sum = (685869831847968768000000 : ℤ) := by decide +kernel
theorem pos122 : (rows122.map (finiteEnergyTerm 26 X true)).sum = (50754367556749688832000000 : ℤ) := by decide +kernel
theorem neg122 : (rows122.map (finiteEnergyTerm 26 X false)).sum = (17832615628047187968000000 : ℤ) := by decide +kernel
def rows123 : List (List ℕ) := [[7,7,5,3,2,2],[7,7,5,3,3,1],[7,7,5,4,1,1,1],[7,7,5,4,2,1],[7,7,5,4,3],[7,7,5,5,1,1],[7,7,5,5,2],[7,7,6,1,1,1,1,1,1]]
theorem norm123 : (rows123.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos123 : (rows123.map (finiteEnergyTerm 26 X true)).sum = (381038795471093760000000 : ℤ) := by decide +kernel
theorem neg123 : (rows123.map (finiteEnergyTerm 26 X false)).sum = (381038795471093760000000 : ℤ) := by decide +kernel
def rows124 : List (List ℕ) := [[7,7,6,2,1,1,1,1],[7,7,6,2,2,1,1],[7,7,6,2,2,2],[7,7,6,3,1,1,1],[7,7,6,3,2,1],[7,7,6,3,3],[7,7,6,4,1,1],[7,7,6,4,2]]
theorem norm124 : (rows124.map (sourceTerm 26 X)).sum = (3657972436522500096000000 : ℤ) := by decide +kernel
theorem pos124 : (rows124.map (finiteEnergyTerm 26 X true)).sum = (466010446861147668480000000 : ℤ) := by decide +kernel
theorem neg124 : (rows124.map (finiteEnergyTerm 26 X false)).sum = (261163990415887663104000000 : ℤ) := by decide +kernel
def rows125 : List (List ℕ) := [[7,7,6,5,1],[7,7,6,6],[7,7,7,1,1,1,1,1],[7,7,7,2,1,1,1],[7,7,7,2,2,1],[7,7,7,3,1,1],[7,7,7,3,2],[7,7,7,4,1]]
theorem norm125 : (rows125.map (sourceTerm 26 X)).sum = (914493109130625024000000 : ℤ) := by decide +kernel
theorem pos125 : (rows125.map (finiteEnergyTerm 26 X true)).sum = (8230437982175625216000000 : ℤ) := by decide +kernel
theorem neg125 : (rows125.map (finiteEnergyTerm 26 X false)).sum = (22862327728265625600000000 : ℤ) := by decide +kernel
def rows126 : List (List ℕ) := [[7,7,7,5],[8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,2,1,1,1,1,1,1,1,1],[8,2,2,2,2,2,2,1,1,1,1,1,1]]
theorem norm126 : (rows126.map (sourceTerm 26 X)).sum = (4492655237947179663360000 : ℤ) := by decide +kernel
theorem pos126 : (rows126.map (finiteEnergyTerm 26 X true)).sum = (4598709588750303181229144844533760000 : ℤ) := by decide +kernel
theorem neg126 : (rows126.map (finiteEnergyTerm 26 X false)).sum = (4598968848742300122858511785000960000 : ℤ) := by decide +kernel
def rows127 : List (List ℕ) := [[8,2,2,2,2,2,2,2,1,1,1,1],[8,2,2,2,2,2,2,2,2,1,1],[8,2,2,2,2,2,2,2,2,2],[8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,2,1,1,1,1,1,1,1,1,1],[8,3,2,2,2,2,1,1,1,1,1,1,1]]
theorem norm127 : (rows127.map (sourceTerm 26 X)).sum = (289843510421678653440000 : ℤ) := by decide +kernel
theorem pos127 : (rows127.map (finiteEnergyTerm 26 X true)).sum = (1290796869208097187295619420160000 : ℤ) := by decide +kernel
theorem neg127 : (rows127.map (finiteEnergyTerm 26 X false)).sum = (1290574408516978340495531151360000 : ℤ) := by decide +kernel
def rows128 : List (List ℕ) := [[8,3,2,2,2,2,2,1,1,1,1,1],[8,3,2,2,2,2,2,2,1,1,1],[8,3,2,2,2,2,2,2,2,1],[8,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,3,2,1,1,1,1,1,1,1,1,1,1],[8,3,3,2,2,1,1,1,1,1,1,1,1],[8,3,3,2,2,2,1,1,1,1,1,1],[8,3,3,2,2,2,2,1,1,1,1]]
theorem norm128 : (rows128.map (sourceTerm 26 X)).sum = (2088473637977064898560000 : ℤ) := by decide +kernel
theorem pos128 : (rows128.map (finiteEnergyTerm 26 X true)).sum = (7449398610179886960561561600000 : ℤ) := by decide +kernel
theorem neg128 : (rows128.map (finiteEnergyTerm 26 X false)).sum = (6820584771584789557533941760000 : ℤ) := by decide +kernel
def rows129 : List (List ℕ) := [[8,3,3,2,2,2,2,2,1,1],[8,3,3,2,2,2,2,2,2],[8,3,3,3,1,1,1,1,1,1,1,1,1],[8,3,3,3,2,1,1,1,1,1,1,1],[8,3,3,3,2,2,1,1,1,1,1],[8,3,3,3,2,2,2,1,1,1],[8,3,3,3,2,2,2,2,1],[8,3,3,3,3,1,1,1,1,1,1]]
theorem norm129 : (rows129.map (sourceTerm 26 X)).sum = (3240734955481652428800000 : ℤ) := by decide +kernel
theorem pos129 : (rows129.map (finiteEnergyTerm 26 X true)).sum = (90002307187535453699788800000 : ℤ) := by decide +kernel
theorem neg129 : (rows129.map (finiteEnergyTerm 26 X false)).sum = (261959384760156182337638400000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
