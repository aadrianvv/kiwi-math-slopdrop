import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows80 : List (List ℕ) := [[6,6,3,3,3,2,2,1],[6,6,3,3,3,3,1,1],[6,6,3,3,3,3,2],[6,6,4,1,1,1,1,1,1,1,1,1,1],[6,6,4,2,1,1,1,1,1,1,1,1],[6,6,4,2,2,1,1,1,1,1,1],[6,6,4,2,2,2,1,1,1,1],[6,6,4,2,2,2,2,1,1]]
theorem norm80 : (rows80.map (sourceTerm 26 X)).sum = (1138035869140333363200000 : ℤ) := by decide +kernel
theorem pos80 : (rows80.map (finiteEnergyTerm 26 X true)).sum = (91477188251144127870197760000 : ℤ) := by decide +kernel
theorem neg80 : (rows80.map (finiteEnergyTerm 26 X false)).sum = (82627821332708895637954560000 : ℤ) := by decide +kernel
def rows81 : List (List ℕ) := [[6,6,4,2,2,2,2,2],[6,6,4,3,1,1,1,1,1,1,1],[6,6,4,3,2,1,1,1,1,1],[6,6,4,3,2,2,1,1,1],[6,6,4,3,2,2,2,1],[6,6,4,3,3,1,1,1,1],[6,6,4,3,3,2,1,1],[6,6,4,3,3,2,2]]
theorem norm81 : (rows81.map (sourceTerm 26 X)).sum = (1742617424621135462400000 : ℤ) := by decide +kernel
theorem pos81 : (rows81.map (finiteEnergyTerm 26 X true)).sum = (7316144759646457736601600000 : ℤ) := by decide +kernel
theorem neg81 : (rows81.map (finiteEnergyTerm 26 X false)).sum = (9825513851100892802457600000 : ℤ) := by decide +kernel
def rows82 : List (List ℕ) := [[6,6,4,3,3,3,1],[6,6,4,4,1,1,1,1,1,1],[6,6,4,4,2,1,1,1,1],[6,6,4,4,2,2,1,1],[6,6,4,4,2,2,2],[6,6,4,4,3,1,1,1],[6,6,4,4,3,2,1],[6,6,4,4,3,3]]
theorem norm82 : (rows82.map (sourceTerm 26 X)).sum = (2240508117370031308800000 : ℤ) := by decide +kernel
theorem pos82 : (rows82.map (finiteEnergyTerm 26 X true)).sum = (11752025202635156722483200000 : ℤ) := by decide +kernel
theorem neg82 : (rows82.map (finiteEnergyTerm 26 X false)).sum = (10891670085565064699904000000 : ℤ) := by decide +kernel
def rows83 : List (List ℕ) := [[6,6,4,4,4,1,1],[6,6,4,4,4,2],[6,6,5,1,1,1,1,1,1,1,1,1],[6,6,5,2,1,1,1,1,1,1,1],[6,6,5,2,2,1,1,1,1,1],[6,6,5,2,2,2,1,1,1],[6,6,5,2,2,2,2,1],[6,6,5,3,1,1,1,1,1,1]]
theorem norm83 : (rows83.map (sourceTerm 26 X)).sum = (2043130021316004741120000 : ℤ) := by decide +kernel
theorem pos83 : (rows83.map (finiteEnergyTerm 26 X true)).sum = (5122068283464721337548800000 : ℤ) := by decide +kernel
theorem neg83 : (rows83.map (finiteEnergyTerm 26 X false)).sum = (4797130591928427654021120000 : ℤ) := by decide +kernel
def rows84 : List (List ℕ) := [[6,6,5,3,2,1,1,1,1],[6,6,5,3,2,2,1,1],[6,6,5,3,2,2,2],[6,6,5,3,3,1,1,1],[6,6,5,3,3,2,1],[6,6,5,3,3,3],[6,6,5,4,1,1,1,1,1],[6,6,5,4,2,1,1,1]]
theorem norm84 : (rows84.map (sourceTerm 26 X)).sum = (746836039123343769600000 : ℤ) := by decide +kernel
theorem pos84 : (rows84.map (finiteEnergyTerm 26 X true)).sum = (11195109568260879273492480000 : ℤ) := by decide +kernel
theorem neg84 : (rows84.map (finiteEnergyTerm 26 X false)).sum = (11876224035941368791367680000 : ℤ) := by decide +kernel
def rows85 : List (List ℕ) := [[6,6,5,4,2,2,1],[6,6,5,4,3,1,1],[6,6,5,4,3,2],[6,6,5,4,4,1],[6,6,5,5,1,1,1,1],[6,6,5,5,2,1,1],[6,6,5,5,2,2],[6,6,5,5,3,1]]
theorem norm85 : (rows85.map (sourceTerm 26 X)).sum = (3099369562361876643840000 : ℤ) := by decide +kernel
theorem pos85 : (rows85.map (finiteEnergyTerm 26 X true)).sum = (976488121153771978752000000 : ℤ) := by decide +kernel
theorem neg85 : (rows85.map (finiteEnergyTerm 26 X false)).sum = (816963943197025749565440000 : ℤ) := by decide +kernel
def rows86 : List (List ℕ) := [[6,6,5,5,4],[6,6,6,1,1,1,1,1,1,1,1],[6,6,6,2,1,1,1,1,1,1],[6,6,6,2,2,1,1,1,1],[6,6,6,2,2,2,1,1],[6,6,6,2,2,2,2],[6,6,6,3,1,1,1,1,1],[6,6,6,3,2,1,1,1]]
theorem norm86 : (rows86.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos86 : (rows86.map (finiteEnergyTerm 26 X true)).sum = (171955125129832734753423360000 : ℤ) := by decide +kernel
theorem neg86 : (rows86.map (finiteEnergyTerm 26 X false)).sum = (171955125129832734753423360000 : ℤ) := by decide +kernel
def rows87 : List (List ℕ) := [[6,6,6,3,2,2,1],[6,6,6,3,3,1,1],[6,6,6,3,3,2],[6,6,6,4,1,1,1,1],[6,6,6,4,2,1,1],[6,6,6,4,2,2],[6,6,6,4,3,1],[6,6,6,4,4]]
theorem norm87 : (rows87.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos87 : (rows87.map (finiteEnergyTerm 26 X true)).sum = (5461238536089451315200000000 : ℤ) := by decide +kernel
theorem neg87 : (rows87.map (finiteEnergyTerm 26 X false)).sum = (5461238536089451315200000000 : ℤ) := by decide +kernel
def rows88 : List (List ℕ) := [[6,6,6,5,1,1,1],[6,6,6,5,2,1],[6,6,6,5,3],[6,6,6,6,1,1],[6,6,6,6,2],[7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm88 : (rows88.map (sourceTerm 26 X)).sum = (1919065970540759040000000 : ℤ) := by decide +kernel
theorem pos88 : (rows88.map (finiteEnergyTerm 26 X true)).sum = (733359865314915176146948339200000000000 : ℤ) := by decide +kernel
theorem neg88 : (rows88.map (finiteEnergyTerm 26 X false)).sum = (733360136069024322248694560256000000000 : ℤ) := by decide +kernel
def rows89 : List (List ℕ) := [[7,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,2,2,1,1,1,1,1,1,1],[7,2,2,2,2,2,2,2,1,1,1,1,1],[7,2,2,2,2,2,2,2,2,1,1,1],[7,2,2,2,2,2,2,2,2,2,1],[7,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm89 : (rows89.map (sourceTerm 26 X)).sum = (1403853728844542976000000 : ℤ) := by decide +kernel
theorem pos89 : (rows89.map (finiteEnergyTerm 26 X true)).sum = (13347716381253449130482426880000000 : ℤ) := by decide +kernel
theorem neg89 : (rows89.map (finiteEnergyTerm 26 X false)).sum = (13531753941548794528506209280000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
