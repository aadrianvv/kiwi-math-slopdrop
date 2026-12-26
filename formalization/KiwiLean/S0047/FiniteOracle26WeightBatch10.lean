import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows100 : List (List ℕ) := [[7,4,4,4,4,1,1,1],[7,4,4,4,4,2,1],[7,4,4,4,4,3],[7,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,2,1,1,1,1,1,1,1,1,1,1],[7,5,2,2,2,1,1,1,1,1,1,1,1],[7,5,2,2,2,2,1,1,1,1,1,1]]
theorem norm100 : (rows100.map (sourceTerm 26 X)).sum = (1748502597683761920000000 : ℤ) := by decide +kernel
theorem pos100 : (rows100.map (finiteEnergyTerm 26 X true)).sum = (11018310294427173542367763200000000 : ℤ) := by decide +kernel
theorem neg100 : (rows100.map (finiteEnergyTerm 26 X false)).sum = (11017642016734338808561939200000000 : ℤ) := by decide +kernel
def rows101 : List (List ℕ) := [[7,5,2,2,2,2,2,1,1,1,1],[7,5,2,2,2,2,2,2,1,1],[7,5,2,2,2,2,2,2,2],[7,5,3,1,1,1,1,1,1,1,1,1,1,1],[7,5,3,2,1,1,1,1,1,1,1,1,1],[7,5,3,2,2,1,1,1,1,1,1,1],[7,5,3,2,2,2,1,1,1,1,1],[7,5,3,2,2,2,2,1,1,1]]
theorem norm101 : (rows101.map (sourceTerm 26 X)).sum = (1816548332579537356800000 : ℤ) := by decide +kernel
theorem pos101 : (rows101.map (finiteEnergyTerm 26 X true)).sum = (32447869413649984271116339200000 : ℤ) := by decide +kernel
theorem neg101 : (rows101.map (finiteEnergyTerm 26 X false)).sum = (32412782865579573214056499200000 : ℤ) := by decide +kernel
def rows102 : List (List ℕ) := [[7,5,3,2,2,2,2,2,1],[7,5,3,3,1,1,1,1,1,1,1,1],[7,5,3,3,2,1,1,1,1,1,1],[7,5,3,3,2,2,1,1,1,1],[7,5,3,3,2,2,2,1,1],[7,5,3,3,2,2,2,2],[7,5,3,3,3,1,1,1,1,1],[7,5,3,3,3,2,1,1,1]]
theorem norm102 : (rows102.map (sourceTerm 26 X)).sum = (1360308499831804723200000 : ℤ) := by decide +kernel
theorem pos102 : (rows102.map (finiteEnergyTerm 26 X true)).sum = (49166963745205066938777600000 : ℤ) := by decide +kernel
theorem neg102 : (rows102.map (finiteEnergyTerm 26 X false)).sum = (49925535779228920396185600000 : ℤ) := by decide +kernel
def rows103 : List (List ℕ) := [[7,5,3,3,3,2,2,1],[7,5,3,3,3,3,1,1],[7,5,3,3,3,3,2],[7,5,4,1,1,1,1,1,1,1,1,1,1],[7,5,4,2,1,1,1,1,1,1,1,1],[7,5,4,2,2,1,1,1,1,1,1],[7,5,4,2,2,2,1,1,1,1],[7,5,4,2,2,2,2,1,1]]
theorem norm103 : (rows103.map (sourceTerm 26 X)).sum = (931878004173993676800000 : ℤ) := by decide +kernel
theorem pos103 : (rows103.map (finiteEnergyTerm 26 X true)).sum = (8005353840855153912729600000 : ℤ) := by decide +kernel
theorem neg103 : (rows103.map (finiteEnergyTerm 26 X false)).sum = (8841423450295895774515200000 : ℤ) := by decide +kernel
def rows104 : List (List ℕ) := [[7,5,4,2,2,2,2,2],[7,5,4,3,1,1,1,1,1,1,1],[7,5,4,3,2,1,1,1,1,1],[7,5,4,3,2,2,1,1,1],[7,5,4,3,2,2,2,1],[7,5,4,3,3,1,1,1,1],[7,5,4,3,3,2,1,1],[7,5,4,3,3,2,2]]
theorem norm104 : (rows104.map (sourceTerm 26 X)).sum = (2155488836130543513600000 : ℤ) := by decide +kernel
theorem pos104 : (rows104.map (finiteEnergyTerm 26 X true)).sum = (1327256003966406203289600000 : ℤ) := by decide +kernel
theorem neg104 : (rows104.map (finiteEnergyTerm 26 X false)).sum = (1638486586913218230988800000 : ℤ) := by decide +kernel
def rows105 : List (List ℕ) := [[7,5,4,3,3,3,1],[7,5,4,4,1,1,1,1,1,1],[7,5,4,4,2,1,1,1,1],[7,5,4,4,2,2,1,1],[7,5,4,4,2,2,2],[7,5,4,4,3,1,1,1],[7,5,4,4,3,2,1],[7,5,4,4,3,3]]
theorem norm105 : (rows105.map (sourceTerm 26 X)).sum = (1980449139461009817600000 : ℤ) := by decide +kernel
theorem pos105 : (rows105.map (finiteEnergyTerm 26 X true)).sum = (432138003137744788684800000 : ℤ) := by decide +kernel
theorem neg105 : (rows105.map (finiteEnergyTerm 26 X false)).sum = (689956472929396248576000000 : ℤ) := by decide +kernel
def rows106 : List (List ℕ) := [[7,5,4,4,4,1,1],[7,5,4,4,4,2],[7,5,5,1,1,1,1,1,1,1,1,1],[7,5,5,2,1,1,1,1,1,1,1],[7,5,5,2,2,1,1,1,1,1],[7,5,5,2,2,2,1,1,1],[7,5,5,2,2,2,2,1],[7,5,5,3,1,1,1,1,1,1]]
theorem norm106 : (rows106.map (sourceTerm 26 X)).sum = (540122492580275404800000 : ℤ) := by decide +kernel
theorem pos106 : (rows106.map (finiteEnergyTerm 26 X true)).sum = (11642640395619269836800000 : ℤ) := by decide +kernel
theorem neg106 : (rows106.map (finiteEnergyTerm 26 X false)).sum = (33247540098830286028800000 : ℤ) := by decide +kernel
def rows107 : List (List ℕ) := [[7,5,5,3,2,1,1,1,1],[7,5,5,3,2,2,1,1],[7,5,5,3,2,2,2],[7,5,5,3,3,1,1,1],[7,5,5,3,3,2,1],[7,5,5,3,3,3],[7,5,5,4,1,1,1,1,1],[7,5,5,4,2,1,1,1]]
theorem norm107 : (rows107.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos107 : (rows107.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg107 : (rows107.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows108 : List (List ℕ) := [[7,5,5,4,2,2,1],[7,5,5,4,3,1,1],[7,5,5,4,3,2],[7,5,5,4,4,1],[7,5,5,5,1,1,1,1],[7,5,5,5,2,1,1],[7,5,5,5,2,2],[7,5,5,5,3,1]]
theorem norm108 : (rows108.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos108 : (rows108.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg108 : (rows108.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows109 : List (List ℕ) := [[7,5,5,5,4],[7,6,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,6,2,1,1,1,1,1,1,1,1,1,1,1],[7,6,2,2,1,1,1,1,1,1,1,1,1],[7,6,2,2,2,1,1,1,1,1,1,1],[7,6,2,2,2,2,1,1,1,1,1],[7,6,2,2,2,2,2,1,1,1],[7,6,2,2,2,2,2,2,1]]
theorem norm109 : (rows109.map (sourceTerm 26 X)).sum = (4081820363333262950400000 : ℤ) := by decide +kernel
theorem pos109 : (rows109.map (finiteEnergyTerm 26 X true)).sum = (2999491355962730016125337600000 : ℤ) := by decide +kernel
theorem neg109 : (rows109.map (finiteEnergyTerm 26 X false)).sum = (3464329058939122000916889600000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
