import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows40 : List (List ℕ) := [[5,4,4,4,4,1,1,1,1,1],[5,4,4,4,4,2,1,1,1],[5,4,4,4,4,2,2,1],[5,4,4,4,4,3,1,1],[5,4,4,4,4,3,2],[5,4,4,4,4,4,1],[5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm40 : (rows40.map (sourceTerm 26 X)).sum = (819122197617618935040000 : ℤ) := by decide +kernel
theorem pos40 : (rows40.map (finiteEnergyTerm 26 X true)).sum = (164720850752271884932234117704960000 : ℤ) := by decide +kernel
theorem neg40 : (rows40.map (finiteEnergyTerm 26 X false)).sum = (164721667499199070748155606498560000 : ℤ) := by decide +kernel
def rows41 : List (List ℕ) := [[5,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,2,1,1,1,1,1,1,1,1],[5,5,2,2,2,2,2,1,1,1,1,1,1],[5,5,2,2,2,2,2,2,1,1,1,1],[5,5,2,2,2,2,2,2,2,1,1],[5,5,2,2,2,2,2,2,2,2],[5,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm41 : (rows41.map (sourceTerm 26 X)).sum = (2633318889650325676800000 : ℤ) := by decide +kernel
theorem pos41 : (rows41.map (finiteEnergyTerm 26 X true)).sum = (2575657545550156810043709408000000 : ℤ) := by decide +kernel
theorem neg41 : (rows41.map (finiteEnergyTerm 26 X false)).sum = (2581363627706463731130007008000000 : ℤ) := by decide +kernel
def rows42 : List (List ℕ) := [[5,5,3,2,1,1,1,1,1,1,1,1,1,1,1],[5,5,3,2,2,1,1,1,1,1,1,1,1,1],[5,5,3,2,2,2,1,1,1,1,1,1,1],[5,5,3,2,2,2,2,1,1,1,1,1],[5,5,3,2,2,2,2,2,1,1,1],[5,5,3,2,2,2,2,2,2,1],[5,5,3,3,1,1,1,1,1,1,1,1,1,1],[5,5,3,3,2,1,1,1,1,1,1,1,1]]
theorem norm42 : (rows42.map (sourceTerm 26 X)).sum = (1384758489207866572800000 : ℤ) := by decide +kernel
theorem pos42 : (rows42.map (finiteEnergyTerm 26 X true)).sum = (3306963219613430958637056000000 : ℤ) := by decide +kernel
theorem neg42 : (rows42.map (finiteEnergyTerm 26 X false)).sum = (3466804802886804608925696000000 : ℤ) := by decide +kernel
def rows43 : List (List ℕ) := [[5,5,3,3,2,2,1,1,1,1,1,1],[5,5,3,3,2,2,2,1,1,1,1],[5,5,3,3,2,2,2,2,1,1],[5,5,3,3,2,2,2,2,2],[5,5,3,3,3,1,1,1,1,1,1,1],[5,5,3,3,3,2,1,1,1,1,1],[5,5,3,3,3,2,2,1,1,1],[5,5,3,3,3,2,2,2,1]]
theorem norm43 : (rows43.map (sourceTerm 26 X)).sum = (2405434409343103057920000 : ℤ) := by decide +kernel
theorem pos43 : (rows43.map (finiteEnergyTerm 26 X true)).sum = (313504038091684194424750080000 : ℤ) := by decide +kernel
theorem neg43 : (rows43.map (finiteEnergyTerm 26 X false)).sum = (314638482035112553610772480000 : ℤ) := by decide +kernel
def rows44 : List (List ℕ) := [[5,5,3,3,3,3,1,1,1,1],[5,5,3,3,3,3,2,1,1],[5,5,3,3,3,3,2,2],[5,5,3,3,3,3,3,1],[5,5,4,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,4,2,1,1,1,1,1,1,1,1,1,1],[5,5,4,2,2,1,1,1,1,1,1,1,1],[5,5,4,2,2,2,1,1,1,1,1,1]]
theorem norm44 : (rows44.map (sourceTerm 26 X)).sum = (3202837471948756561920000 : ℤ) := by decide +kernel
theorem pos44 : (rows44.map (finiteEnergyTerm 26 X true)).sum = (5531449524116577352319508480000 : ℤ) := by decide +kernel
theorem neg44 : (rows44.map (finiteEnergyTerm 26 X false)).sum = (5364044396198783994171432960000 : ℤ) := by decide +kernel
def rows45 : List (List ℕ) := [[5,5,4,2,2,2,2,1,1,1,1],[5,5,4,2,2,2,2,2,1,1],[5,5,4,2,2,2,2,2,2],[5,5,4,3,1,1,1,1,1,1,1,1,1],[5,5,4,3,2,1,1,1,1,1,1,1],[5,5,4,3,2,2,1,1,1,1,1],[5,5,4,3,2,2,2,1,1,1],[5,5,4,3,2,2,2,2,1]]
theorem norm45 : (rows45.map (sourceTerm 26 X)).sum = (702492649300395233280000 : ℤ) := by decide +kernel
theorem pos45 : (rows45.map (finiteEnergyTerm 26 X true)).sum = (287676355161981006669127680000 : ℤ) := by decide +kernel
theorem neg45 : (rows45.map (finiteEnergyTerm 26 X false)).sum = (279979649651785606615572480000 : ℤ) := by decide +kernel
def rows46 : List (List ℕ) := [[5,5,4,3,3,1,1,1,1,1,1],[5,5,4,3,3,2,1,1,1,1],[5,5,4,3,3,2,2,1,1],[5,5,4,3,3,2,2,2],[5,5,4,3,3,3,1,1,1],[5,5,4,3,3,3,2,1],[5,5,4,3,3,3,3],[5,5,4,4,1,1,1,1,1,1,1,1]]
theorem norm46 : (rows46.map (sourceTerm 26 X)).sum = (1392149054178357995520000 : ℤ) := by decide +kernel
theorem pos46 : (rows46.map (finiteEnergyTerm 26 X true)).sum = (2413103092942747184179200000 : ℤ) := by decide +kernel
theorem neg46 : (rows46.map (finiteEnergyTerm 26 X false)).sum = (2846809451762650994780160000 : ℤ) := by decide +kernel
def rows47 : List (List ℕ) := [[5,5,4,4,2,1,1,1,1,1,1],[5,5,4,4,2,2,1,1,1,1],[5,5,4,4,2,2,2,1,1],[5,5,4,4,2,2,2,2],[5,5,4,4,3,1,1,1,1,1],[5,5,4,4,3,2,1,1,1],[5,5,4,4,3,2,2,1],[5,5,4,4,3,3,1,1]]
theorem norm47 : (rows47.map (sourceTerm 26 X)).sum = (2187996208369171200000000 : ℤ) := by decide +kernel
theorem pos47 : (rows47.map (finiteEnergyTerm 26 X true)).sum = (6138575647115812295915520000 : ℤ) := by decide +kernel
theorem neg47 : (rows47.map (finiteEnergyTerm 26 X false)).sum = (6972324730292135196702720000 : ℤ) := by decide +kernel
def rows48 : List (List ℕ) := [[5,5,4,4,3,3,2],[5,5,4,4,4,1,1,1,1],[5,5,4,4,4,2,1,1],[5,5,4,4,4,2,2],[5,5,4,4,4,3,1],[5,5,4,4,4,4],[5,5,5,1,1,1,1,1,1,1,1,1,1,1],[5,5,5,2,1,1,1,1,1,1,1,1,1]]
theorem norm48 : (rows48.map (sourceTerm 26 X)).sum = (945214362015481958400000 : ℤ) := by decide +kernel
theorem pos48 : (rows48.map (finiteEnergyTerm 26 X true)).sum = (165062433959370275328000000 : ℤ) := by decide +kernel
theorem neg48 : (rows48.map (finiteEnergyTerm 26 X false)).sum = (361667021258590522675200000 : ℤ) := by decide +kernel
def rows49 : List (List ℕ) := [[5,5,5,2,2,1,1,1,1,1,1,1],[5,5,5,2,2,2,1,1,1,1,1],[5,5,5,2,2,2,2,1,1,1],[5,5,5,2,2,2,2,2,1],[5,5,5,3,1,1,1,1,1,1,1,1],[5,5,5,3,2,1,1,1,1,1,1],[5,5,5,3,2,2,1,1,1,1],[5,5,5,3,2,2,2,1,1]]
theorem norm49 : (rows49.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos49 : (rows49.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg49 : (rows49.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
