import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows70 : List (List ℕ) := [[6,5,3,3,3,3,2,1],[6,5,3,3,3,3,3],[6,5,4,1,1,1,1,1,1,1,1,1,1,1],[6,5,4,2,1,1,1,1,1,1,1,1,1],[6,5,4,2,2,1,1,1,1,1,1,1],[6,5,4,2,2,2,1,1,1,1,1],[6,5,4,2,2,2,2,1,1,1],[6,5,4,2,2,2,2,2,1]]
theorem norm70 : (rows70.map (sourceTerm 26 X)).sum = (424762997251401768960000 : ℤ) := by decide +kernel
theorem pos70 : (rows70.map (finiteEnergyTerm 26 X true)).sum = (81017661725532575245762560000 : ℤ) := by decide +kernel
theorem neg70 : (rows70.map (finiteEnergyTerm 26 X false)).sum = (81578348881904425580789760000 : ℤ) := by decide +kernel
def rows71 : List (List ℕ) := [[6,5,4,3,1,1,1,1,1,1,1,1],[6,5,4,3,2,1,1,1,1,1,1],[6,5,4,3,2,2,1,1,1,1],[6,5,4,3,2,2,2,1,1],[6,5,4,3,2,2,2,2],[6,5,4,3,3,1,1,1,1,1],[6,5,4,3,3,2,1,1,1],[6,5,4,3,3,2,2,1]]
theorem norm71 : (rows71.map (sourceTerm 26 X)).sum = (1553685688533384806400000 : ℤ) := by decide +kernel
theorem pos71 : (rows71.map (finiteEnergyTerm 26 X true)).sum = (11445621047591179303895040000 : ℤ) := by decide +kernel
theorem neg71 : (rows71.map (finiteEnergyTerm 26 X false)).sum = (9340087540663282595512320000 : ℤ) := by decide +kernel
def rows72 : List (List ℕ) := [[6,5,4,3,3,3,1,1],[6,5,4,3,3,3,2],[6,5,4,4,1,1,1,1,1,1,1],[6,5,4,4,2,1,1,1,1,1],[6,5,4,4,2,2,1,1,1],[6,5,4,4,2,2,2,1],[6,5,4,4,3,1,1,1,1],[6,5,4,4,3,2,1,1]]
theorem norm72 : (rows72.map (sourceTerm 26 X)).sum = (1358308046155581480960000 : ℤ) := by decide +kernel
theorem pos72 : (rows72.map (finiteEnergyTerm 26 X true)).sum = (3662575289912092040847360000 : ℤ) := by decide +kernel
theorem neg72 : (rows72.map (finiteEnergyTerm 26 X false)).sum = (5926048615485166170562560000 : ℤ) := by decide +kernel
def rows73 : List (List ℕ) := [[6,5,4,4,3,2,2],[6,5,4,4,3,3,1],[6,5,4,4,4,1,1,1],[6,5,4,4,4,2,1],[6,5,4,4,4,3],[6,5,5,1,1,1,1,1,1,1,1,1,1],[6,5,5,2,1,1,1,1,1,1,1,1],[6,5,5,2,2,1,1,1,1,1,1]]
theorem norm73 : (rows73.map (sourceTerm 26 X)).sum = (956883675126784204800000 : ℤ) := by decide +kernel
theorem pos73 : (rows73.map (finiteEnergyTerm 26 X true)).sum = (7242092410005287138304000000 : ℤ) := by decide +kernel
theorem neg73 : (rows73.map (finiteEnergyTerm 26 X false)).sum = (10516034896512245388288000000 : ℤ) := by decide +kernel
def rows74 : List (List ℕ) := [[6,5,5,2,2,2,1,1,1,1],[6,5,5,2,2,2,2,1,1],[6,5,5,2,2,2,2,2],[6,5,5,3,1,1,1,1,1,1,1],[6,5,5,3,2,1,1,1,1,1],[6,5,5,3,2,2,1,1,1],[6,5,5,3,2,2,2,1],[6,5,5,3,3,1,1,1,1]]
theorem norm74 : (rows74.map (sourceTerm 26 X)).sum = (1951109152209735598080000 : ℤ) := by decide +kernel
theorem pos74 : (rows74.map (finiteEnergyTerm 26 X true)).sum = (15446249670158776678809600000 : ℤ) := by decide +kernel
theorem neg74 : (rows74.map (finiteEnergyTerm 26 X false)).sum = (22801837819484589465600000000 : ℤ) := by decide +kernel
def rows75 : List (List ℕ) := [[6,5,5,3,3,2,1,1],[6,5,5,3,3,2,2],[6,5,5,3,3,3,1],[6,5,5,4,1,1,1,1,1,1],[6,5,5,4,2,1,1,1,1],[6,5,5,4,2,2,1,1],[6,5,5,4,2,2,2],[6,5,5,4,3,1,1,1]]
theorem norm75 : (rows75.map (sourceTerm 26 X)).sum = (2016457305633028177920000 : ℤ) := by decide +kernel
theorem pos75 : (rows75.map (finiteEnergyTerm 26 X true)).sum = (450640866007025630576640000 : ℤ) := by decide +kernel
theorem neg75 : (rows75.map (finiteEnergyTerm 26 X false)).sum = (224797647776126474649600000 : ℤ) := by decide +kernel
def rows76 : List (List ℕ) := [[6,5,5,4,3,2,1],[6,5,5,4,3,3],[6,5,5,4,4,1,1],[6,5,5,4,4,2],[6,5,5,5,1,1,1,1,1],[6,5,5,5,2,1,1,1],[6,5,5,5,2,2,1],[6,5,5,5,3,1,1]]
theorem norm76 : (rows76.map (sourceTerm 26 X)).sum = (1531013880202854727680000 : ℤ) := by decide +kernel
theorem pos76 : (rows76.map (finiteEnergyTerm 26 X true)).sum = (161391268054554588610560000 : ℤ) := by decide +kernel
theorem neg76 : (rows76.map (finiteEnergyTerm 26 X false)).sum = (73563349853649361305600000 : ℤ) := by decide +kernel
def rows77 : List (List ℕ) := [[6,5,5,5,3,2],[6,5,5,5,4,1],[6,5,5,5,5],[6,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,6,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,6,2,2,1,1,1,1,1,1,1,1,1,1],[6,6,2,2,2,1,1,1,1,1,1,1,1],[6,6,2,2,2,2,1,1,1,1,1,1]]
theorem norm77 : (rows77.map (sourceTerm 26 X)).sum = (1026108165527080796160000 : ℤ) := by decide +kernel
theorem pos77 : (rows77.map (finiteEnergyTerm 26 X true)).sum = (10529498291709899901866987520000 : ℤ) := by decide +kernel
theorem neg77 : (rows77.map (finiteEnergyTerm 26 X false)).sum = (9564037223198131689083228160000 : ℤ) := by decide +kernel
def rows78 : List (List ℕ) := [[6,6,2,2,2,2,2,1,1,1,1],[6,6,2,2,2,2,2,2,1,1],[6,6,2,2,2,2,2,2,2],[6,6,3,1,1,1,1,1,1,1,1,1,1,1],[6,6,3,2,1,1,1,1,1,1,1,1,1],[6,6,3,2,2,1,1,1,1,1,1,1],[6,6,3,2,2,2,1,1,1,1,1],[6,6,3,2,2,2,2,1,1,1]]
theorem norm78 : (rows78.map (sourceTerm 26 X)).sum = (757505125396534394880000 : ℤ) := by decide +kernel
theorem pos78 : (rows78.map (finiteEnergyTerm 26 X true)).sum = (10146331231650032011893780480000 : ℤ) := by decide +kernel
theorem neg78 : (rows78.map (finiteEnergyTerm 26 X false)).sum = (10254321162326561955227873280000 : ℤ) := by decide +kernel
def rows79 : List (List ℕ) := [[6,6,3,2,2,2,2,2,1],[6,6,3,3,1,1,1,1,1,1,1,1],[6,6,3,3,2,1,1,1,1,1,1],[6,6,3,3,2,2,1,1,1,1],[6,6,3,3,2,2,2,1,1],[6,6,3,3,2,2,2,2],[6,6,3,3,3,1,1,1,1,1],[6,6,3,3,3,2,1,1,1]]
theorem norm79 : (rows79.map (sourceTerm 26 X)).sum = (2400544411467890688000000 : ℤ) := by decide +kernel
theorem pos79 : (rows79.map (finiteEnergyTerm 26 X true)).sum = (945903918397676110000128000000 : ℤ) := by decide +kernel
theorem neg79 : (rows79.map (finiteEnergyTerm 26 X false)).sum = (894052159109969671139328000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
