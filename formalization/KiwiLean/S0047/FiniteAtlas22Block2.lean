import KiwiLean.S0047.FiniteAtlas22Data
namespace KiwiLean.S0047.FiniteAtlas22
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows9 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,1,1,1,1]]
theorem src9 : rows9.all sourceCheck = true := by decide +kernel
theorem norm9 : (rows9.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 22 X true)).sum = (1409741219907120421601280000000 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 22 X false)).sum = (1409741219907120421601280000000 : ℤ) := by decide +kernel
theorem trg9 : rows9.all targetCheck = true := by decide +kernel

def rows10 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,1,1]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem norm10 : (rows10.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 22 X true)).sum = (845844731944272252960768000000 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 22 X false)).sum = (845844731944272252960768000000 : ℤ) := by decide +kernel
theorem trg10 : rows10.all targetCheck = true := by decide +kernel

def rows11 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2]]
theorem src11 : rows11.all sourceCheck = true := by decide +kernel
theorem norm11 : (rows11.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 22 X true)).sum = (76894975631297477541888000000 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 22 X false)).sum = (76894975631297477541888000000 : ℤ) := by decide +kernel
theorem trg11 : rows11.all targetCheck = true := by decide +kernel

def rows12 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by decide +kernel
theorem norm12 : (rows12.map (sourceTerm 22 X)).sum = (15036581400608768000 : ℤ) := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 22 X true)).sum = (73408692774439938137414516932608000 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 22 X false)).sum = (73408696976945506982372309270528000 : ℤ) := by decide +kernel
theorem trg12 : rows12.all targetCheck = true := by decide +kernel

def rows13 : List (List ℕ) := [[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src13 : rows13.all sourceCheck = true := by decide +kernel
theorem norm13 : (rows13.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 22 X true)).sum = (2571255419504099328000 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 22 X false)).sum = (2571255419504099328000 : ℤ) := by decide +kernel
theorem trg13 : rows13.all targetCheck = true := by decide +kernel

def rows14 : List (List ℕ) := [[3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src14 : rows14.all sourceCheck = true := by decide +kernel
theorem norm14 : (rows14.map (sourceTerm 22 X)).sum = (223743075139584000 : ℤ) := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 22 X true)).sum = (1366703325637302569140224000 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 22 X false)).sum = (1429236257439642264797184000 : ℤ) := by decide +kernel
theorem trg14 : rows14.all targetCheck = true := by decide +kernel

def rows15 : List (List ℕ) := [[3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src15 : rows15.all sourceCheck = true := by decide +kernel
theorem norm15 : (rows15.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 22 X true)).sum = (6119587898419756400640000 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 22 X false)).sum = (6119587898419756400640000 : ℤ) := by decide +kernel
theorem trg15 : rows15.all targetCheck = true := by decide +kernel

def rows16 : List (List ℕ) := [[3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src16 : rows16.all sourceCheck = true := by decide +kernel
theorem norm16 : (rows16.map (sourceTerm 22 X)).sum = (4248667885554892800 : ℤ) := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 22 X true)).sum = (264105900038300657437900800 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 22 X false)).sum = (1451546713446479515798732800 : ℤ) := by decide +kernel
theorem trg16 : rows16.all targetCheck = true := by decide +kernel

def rows17 : List (List ℕ) := [[3,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,1,1,1,1,1,1,1]]
theorem src17 : rows17.all sourceCheck = true := by decide +kernel
theorem norm17 : (rows17.map (sourceTerm 22 X)).sum = (1486773449441280000 : ℤ) := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 22 X true)).sum = (8982165674039562371727360000 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 22 X false)).sum = (9397697205736976266690560000 : ℤ) := by decide +kernel
theorem trg17 : rows17.all targetCheck = true := by decide +kernel

def rows18 : List (List ℕ) := [[3,2,2,2,2,2,2,2,1,1,1,1,1],[3,2,2,2,2,2,2,2,2,1,1,1]]
theorem src18 : rows18.all sourceCheck = true := by decide +kernel
theorem norm18 : (rows18.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 22 X true)).sum = (53162389970547028791459840000 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 22 X false)).sum = (53162389970547028791459840000 : ℤ) := by decide +kernel
theorem trg18 : rows18.all targetCheck = true := by decide +kernel

def rows19 : List (List ℕ) := [[3,2,2,2,2,2,2,2,2,2,1]]
theorem src19 : rows19.all sourceCheck = true := by decide +kernel
theorem norm19 : (rows19.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 22 X true)).sum = (9844887031582783109529600000 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 22 X false)).sum = (9844887031582783109529600000 : ℤ) := by decide +kernel
theorem trg19 : rows19.all targetCheck = true := by decide +kernel


#print axioms trg19
end
end KiwiLean.S0047.FiniteAtlas22
