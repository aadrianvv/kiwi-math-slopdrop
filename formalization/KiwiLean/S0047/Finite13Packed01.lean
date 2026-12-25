import KiwiLean.S0047.Finite13PackedData
namespace KiwiLean.S0047.ThirteenPacked
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows12:List (List ℕ):=[[4,1,1,1,1,1,1,1,1,1]]
theorem energy12_false : (rows12.map (finiteEnergyTerm 13 prefixX13 false)).sum=(53813760:ℤ):=by decide
theorem energy12_true : (rows12.map (finiteEnergyTerm 13 prefixX13 true)).sum=(53813760:ℤ):=by decide
theorem source12 : rows12.all sourceCheck=true:=by decide
theorem target12 : rows12.all targetCheck=true:=by decide
def rows13:List (List ℕ):=[[4,2,1,1,1,1,1,1,1],[4,2,2,1,1,1,1,1],[4,2,2,2,1,1,1],[4,2,2,2,2,1],[4,3,1,1,1,1,1,1],[4,3,2,1,1,1,1]]
theorem energy13_false : (rows13.map (finiteEnergyTerm 13 prefixX13 false)).sum=(152746513920:ℤ):=by decide
theorem energy13_true : (rows13.map (finiteEnergyTerm 13 prefixX13 true)).sum=(152746513920:ℤ):=by decide
theorem source13 : rows13.all sourceCheck=true:=by decide
theorem target13 : rows13.all targetCheck=true:=by decide
def rows14:List (List ℕ):=[[4,3,2,2,1,1],[4,3,2,2,2],[4,3,3,1,1,1],[4,3,3,2,1],[4,3,3,3],[4,4,1,1,1,1,1]]
theorem energy14_false : (rows14.map (finiteEnergyTerm 13 prefixX13 false)).sum=(49093524480:ℤ):=by decide
theorem energy14_true : (rows14.map (finiteEnergyTerm 13 prefixX13 true)).sum=(49093524480:ℤ):=by decide
theorem source14 : rows14.all sourceCheck=true:=by decide
theorem target14 : rows14.all targetCheck=true:=by decide
def rows15:List (List ℕ):=[[4,4,2,1,1,1],[4,4,2,2,1],[4,4,3,1,1],[4,4,3,2],[4,4,4,1],[5,1,1,1,1,1,1,1,1]]
theorem energy15_false : (rows15.map (finiteEnergyTerm 13 prefixX13 false)).sum=(490204915200:ℤ):=by decide
theorem energy15_true : (rows15.map (finiteEnergyTerm 13 prefixX13 true)).sum=(511902623232:ℤ):=by decide
theorem source15 : rows15.all sourceCheck=true:=by decide
theorem target15 : rows15.all targetCheck=true:=by decide
def rows16:List (List ℕ):=[[5,2,1,1,1,1,1,1],[5,2,2,1,1,1,1],[5,2,2,2,1,1],[5,2,2,2,2],[5,3,1,1,1,1,1],[5,3,2,1,1,1]]
theorem energy16_false : (rows16.map (finiteEnergyTerm 13 prefixX13 false)).sum=(44170334208:ℤ):=by decide
theorem energy16_true : (rows16.map (finiteEnergyTerm 13 prefixX13 true)).sum=(183766302720:ℤ):=by decide
theorem source16 : rows16.all sourceCheck=true:=by decide
theorem target16 : rows16.all targetCheck=true:=by decide
end
end KiwiLean.S0047.ThirteenPacked
