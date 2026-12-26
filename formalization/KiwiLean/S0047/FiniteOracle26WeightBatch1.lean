import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


def rows10 : List (List ℕ) := [[4,2,2,2,2,2,2,2,2,2,2,1,1],[4,2,2,2,2,2,2,2,2,2,2,2],[4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem norm10 : (rows10.map (sourceTerm 26 X)).sum = (1217429054831539630080000 : ℤ) := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 26 X true)).sum = (4872148182814938215546961169044480000 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 26 X false)).sum = (4872153279070356064758375854330880000 : ℤ) := by decide +kernel
def rows11 : List (List ℕ) := [[4,3,2,2,2,2,2,2,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,2,2,1,1,1,1,1],[4,3,2,2,2,2,2,2,2,2,1,1,1],[4,3,2,2,2,2,2,2,2,2,2,1],[4,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem norm11 : (rows11.map (sourceTerm 26 X)).sum = (198063196110530150400000 : ℤ) := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 26 X true)).sum = (115441822743662429439073608960000 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 26 X false)).sum = (115311499134325683605937480960000 : ℤ) := by decide +kernel
def rows12 : List (List ℕ) := [[4,3,3,2,2,2,2,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,2,1,1,1,1,1,1],[4,3,3,2,2,2,2,2,2,1,1,1,1],[4,3,3,2,2,2,2,2,2,2,1,1],[4,3,3,2,2,2,2,2,2,2,2],[4,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,1,1,1,1,1,1,1,1,1]]
theorem norm12 : (rows12.map (sourceTerm 26 X)).sum = (1950914944305141534720000 : ℤ) := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 26 X true)).sum = (204235410234197612279541692160000 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 26 X false)).sum = (192779495185316707797126117120000 : ℤ) := by decide +kernel
def rows13 : List (List ℕ) := [[4,3,3,3,2,2,2,1,1,1,1,1,1,1],[4,3,3,3,2,2,2,2,1,1,1,1,1],[4,3,3,3,2,2,2,2,2,1,1,1],[4,3,3,3,2,2,2,2,2,2,1],[4,3,3,3,3,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,3,2,1,1,1,1,1,1,1,1],[4,3,3,3,3,2,2,1,1,1,1,1,1],[4,3,3,3,3,2,2,2,1,1,1,1]]
theorem norm13 : (rows13.map (sourceTerm 26 X)).sum = (1105806337690070016000000 : ℤ) := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 26 X true)).sum = (1789571888378618668953108480000 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 26 X false)).sum = (2223432202113444620276858880000 : ℤ) := by decide +kernel
def rows14 : List (List ℕ) := [[4,3,3,3,3,2,2,2,2,1,1],[4,3,3,3,3,2,2,2,2,2],[4,3,3,3,3,3,1,1,1,1,1,1,1],[4,3,3,3,3,3,2,1,1,1,1,1],[4,3,3,3,3,3,2,2,1,1,1],[4,3,3,3,3,3,2,2,2,1],[4,3,3,3,3,3,3,1,1,1,1],[4,3,3,3,3,3,3,2,1,1]]
theorem norm14 : (rows14.map (sourceTerm 26 X)).sum = (1715821224143330304000000 : ℤ) := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 26 X true)).sum = (60550904730506378117529600000 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 26 X false)).sum = (61229280799376748708249600000 : ℤ) := by decide +kernel
def rows15 : List (List ℕ) := [[4,3,3,3,3,3,3,2,2],[4,3,3,3,3,3,3,3,1],[4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem norm15 : (rows15.map (sourceTerm 26 X)).sum = (1195230497967943557120000 : ℤ) := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 26 X true)).sum = (85287301514448049918413892468408320000 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 26 X false)).sum = (85287246272998039516486263042539520000 : ℤ) := by decide +kernel
def rows16 : List (List ℕ) := [[4,4,2,2,2,2,2,2,1,1,1,1,1,1],[4,4,2,2,2,2,2,2,2,1,1,1,1],[4,4,2,2,2,2,2,2,2,2,1,1],[4,4,2,2,2,2,2,2,2,2,2],[4,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem norm16 : (rows16.map (sourceTerm 26 X)).sum = (161420927498573783040000 : ℤ) := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 26 X true)).sum = (4606467146337305089355628072960000 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 26 X false)).sum = (4605818473570866024796064501760000 : ℤ) := by decide +kernel
def rows17 : List (List ℕ) := [[4,4,3,2,2,2,2,1,1,1,1,1,1,1],[4,4,3,2,2,2,2,2,1,1,1,1,1],[4,4,3,2,2,2,2,2,2,1,1,1],[4,4,3,2,2,2,2,2,2,2,1],[4,4,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,2,1,1,1,1,1,1,1,1],[4,4,3,3,2,2,2,1,1,1,1,1,1]]
theorem norm17 : (rows17.map (sourceTerm 26 X)).sum = (1729420829115612272640000 : ℤ) := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 26 X true)).sum = (368774331417010422581588951040000 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 26 X false)).sum = (374789108552516737348296867840000 : ℤ) := by decide +kernel
def rows18 : List (List ℕ) := [[4,4,3,3,2,2,2,2,1,1,1,1],[4,4,3,3,2,2,2,2,2,1,1],[4,4,3,3,2,2,2,2,2,2],[4,4,3,3,3,1,1,1,1,1,1,1,1,1],[4,4,3,3,3,2,1,1,1,1,1,1,1],[4,4,3,3,3,2,2,1,1,1,1,1],[4,4,3,3,3,2,2,2,1,1,1],[4,4,3,3,3,2,2,2,2,1]]
theorem norm18 : (rows18.map (sourceTerm 26 X)).sum = (783912348770629478400000 : ℤ) := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 26 X true)).sum = (2784457949236126034167296000000 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 26 X false)).sum = (2769778611269094654951321600000 : ℤ) := by decide +kernel
def rows19 : List (List ℕ) := [[4,4,3,3,3,3,1,1,1,1,1,1],[4,4,3,3,3,3,2,1,1,1,1],[4,4,3,3,3,3,2,2,1,1],[4,4,3,3,3,3,2,2,2],[4,4,3,3,3,3,3,1,1,1],[4,4,3,3,3,3,3,2,1],[4,4,3,3,3,3,3,3],[4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm19 : (rows19.map (sourceTerm 26 X)).sum = (1455638761439480217600000 : ℤ) := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 26 X true)).sum = (20816360518576578988032000000 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 26 X false)).sum = (19757844905792426418585600000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
