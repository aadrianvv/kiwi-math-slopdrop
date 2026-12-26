import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows50 : List (List ℕ) := [[5,5,5,3,2,2,2,2],[5,5,5,3,3,1,1,1,1,1],[5,5,5,3,3,2,1,1,1],[5,5,5,3,3,2,2,1],[5,5,5,3,3,3,1,1],[5,5,5,3,3,3,2],[5,5,5,4,1,1,1,1,1,1,1],[5,5,5,4,2,1,1,1,1,1]]
theorem norm50 : (rows50.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos50 : (rows50.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg50 : (rows50.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows51 : List (List ℕ) := [[5,5,5,4,2,2,1,1,1],[5,5,5,4,2,2,2,1],[5,5,5,4,3,1,1,1,1],[5,5,5,4,3,2,1,1],[5,5,5,4,3,2,2],[5,5,5,4,3,3,1],[5,5,5,4,4,1,1,1],[5,5,5,4,4,2,1]]
theorem norm51 : (rows51.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos51 : (rows51.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg51 : (rows51.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows52 : List (List ℕ) := [[5,5,5,4,4,3],[5,5,5,5,1,1,1,1,1,1],[5,5,5,5,2,1,1,1,1],[5,5,5,5,2,2,1,1],[5,5,5,5,2,2,2],[5,5,5,5,3,1,1,1],[5,5,5,5,3,2,1],[5,5,5,5,3,3]]
theorem norm52 : (rows52.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos52 : (rows52.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg52 : (rows52.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows53 : List (List ℕ) := [[5,5,5,5,4,1,1],[5,5,5,5,4,2],[5,5,5,5,5,1],[6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm53 : (rows53.map (sourceTerm 26 X)).sum = (2900665824344585256960000 : ℤ) := by decide +kernel
theorem pos53 : (rows53.map (finiteEnergyTerm 26 X true)).sum = (21187275139086165948755663355248640000 : ℤ) := by decide +kernel
theorem neg53 : (rows53.map (finiteEnergyTerm 26 X false)).sum = (21183693125423944096227189095792640000 : ℤ) := by decide +kernel
def rows54 : List (List ℕ) := [[6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,2,1,1,1,1,1,1],[6,2,2,2,2,2,2,2,2,1,1,1,1],[6,2,2,2,2,2,2,2,2,2,1,1],[6,2,2,2,2,2,2,2,2,2,2],[6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm54 : (rows54.map (sourceTerm 26 X)).sum = (3349320187225133721600000 : ℤ) := by decide +kernel
theorem pos54 : (rows54.map (finiteEnergyTerm 26 X true)).sum = (391284610563128230398732195513600000 : ℤ) := by decide +kernel
theorem neg54 : (rows54.map (finiteEnergyTerm 26 X false)).sum = (389279466087585150364947621561600000 : ℤ) := by decide +kernel
def rows55 : List (List ℕ) := [[6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,2,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,2,2,1,1,1,1,1,1,1],[6,3,2,2,2,2,2,2,1,1,1,1,1],[6,3,2,2,2,2,2,2,2,1,1,1],[6,3,2,2,2,2,2,2,2,2,1],[6,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm55 : (rows55.map (sourceTerm 26 X)).sum = (2766854758498133022720000 : ℤ) := by decide +kernel
theorem pos55 : (rows55.map (finiteEnergyTerm 26 X true)).sum = (1339691387913563733717862152960000 : ℤ) := by decide +kernel
theorem neg55 : (rows55.map (finiteEnergyTerm 26 X false)).sum = (1441595091365811332645923388160000 : ℤ) := by decide +kernel
def rows56 : List (List ℕ) := [[6,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,2,1,1,1,1,1,1,1,1],[6,3,3,2,2,2,2,1,1,1,1,1,1],[6,3,3,2,2,2,2,2,1,1,1,1],[6,3,3,2,2,2,2,2,2,1,1],[6,3,3,2,2,2,2,2,2,2],[6,3,3,3,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm56 : (rows56.map (sourceTerm 26 X)).sum = (1615032934604230901760000 : ℤ) := by decide +kernel
theorem pos56 : (rows56.map (finiteEnergyTerm 26 X true)).sum = (57546512155733104808042618880000 : ℤ) := by decide +kernel
theorem neg56 : (rows56.map (finiteEnergyTerm 26 X false)).sum = (56026934127695722369500241920000 : ℤ) := by decide +kernel
def rows57 : List (List ℕ) := [[6,3,3,3,2,1,1,1,1,1,1,1,1,1],[6,3,3,3,2,2,1,1,1,1,1,1,1],[6,3,3,3,2,2,2,1,1,1,1,1],[6,3,3,3,2,2,2,2,1,1,1],[6,3,3,3,2,2,2,2,2,1],[6,3,3,3,3,1,1,1,1,1,1,1,1],[6,3,3,3,3,2,1,1,1,1,1,1],[6,3,3,3,3,2,2,1,1,1,1]]
theorem norm57 : (rows57.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos57 : (rows57.map (finiteEnergyTerm 26 X true)).sum = (477257235578121905786880000000 : ℤ) := by decide +kernel
theorem neg57 : (rows57.map (finiteEnergyTerm 26 X false)).sum = (477257235578121905786880000000 : ℤ) := by decide +kernel
def rows58 : List (List ℕ) := [[6,3,3,3,3,2,2,2,1,1],[6,3,3,3,3,2,2,2,2],[6,3,3,3,3,3,1,1,1,1,1],[6,3,3,3,3,3,2,1,1,1],[6,3,3,3,3,3,2,2,1],[6,3,3,3,3,3,3,1,1],[6,3,3,3,3,3,3,2],[6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm58 : (rows58.map (sourceTerm 26 X)).sum = (1459032187749315379200000 : ℤ) := by decide +kernel
theorem pos58 : (rows58.map (finiteEnergyTerm 26 X true)).sum = (2650592156450579325228077990956800000 : ℤ) := by decide +kernel
theorem neg58 : (rows58.map (finiteEnergyTerm 26 X false)).sum = (2650575657247709955889989076012800000 : ℤ) := by decide +kernel
def rows59 : List (List ℕ) := [[6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,2,1,1,1,1,1,1,1,1],[6,4,2,2,2,2,2,1,1,1,1,1,1],[6,4,2,2,2,2,2,2,1,1,1,1],[6,4,2,2,2,2,2,2,2,1,1],[6,4,2,2,2,2,2,2,2,2]]
theorem norm59 : (rows59.map (sourceTerm 26 X)).sum = (923684226742594437120000 : ℤ) := by decide +kernel
theorem pos59 : (rows59.map (finiteEnergyTerm 26 X true)).sum = (303146720142811376674029707520000 : ℤ) := by decide +kernel
theorem neg59 : (rows59.map (finiteEnergyTerm 26 X false)).sum = (292701403327853561148856869120000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
