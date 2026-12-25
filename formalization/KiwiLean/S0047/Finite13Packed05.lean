import KiwiLean.S0047.Finite13PackedData
namespace KiwiLean.S0047.ThirteenPacked
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows32:List (List ℕ):=[[10,2,1]]
theorem energy32_false : (rows32.map (finiteEnergyTerm 13 prefixX13 false)).sum=(4981616640:ℤ):=by decide
theorem energy32_true : (rows32.map (finiteEnergyTerm 13 prefixX13 true)).sum=(4981616640:ℤ):=by decide
theorem source32 : rows32.all sourceCheck=true:=by decide
theorem target32 : rows32.all targetCheck=true:=by decide
def rows33:List (List ℕ):=[[10,3]]
theorem energy33_false : (rows33.map (finiteEnergyTerm 13 prefixX13 false)).sum=(830269440:ℤ):=by decide
theorem energy33_true : (rows33.map (finiteEnergyTerm 13 prefixX13 true)).sum=(830269440:ℤ):=by decide
theorem source33 : rows33.all sourceCheck=true:=by decide
theorem target33 : rows33.all targetCheck=true:=by decide
def rows34:List (List ℕ):=[[11,1,1]]
theorem energy34_false : (rows34.map (finiteEnergyTerm 13 prefixX13 false)).sum=(0:ℤ):=by decide
theorem energy34_true : (rows34.map (finiteEnergyTerm 13 prefixX13 true)).sum=(0:ℤ):=by decide
theorem source34 : rows34.all sourceCheck=true:=by decide
theorem target34 : rows34.all targetCheck=true:=by decide
def rows35:List (List ℕ):=[[11,2],[12,1],[13]]
theorem energy35_false : (rows35.map (finiteEnergyTerm 13 prefixX13 false)).sum=(2075673600:ℤ):=by decide
theorem energy35_true : (rows35.map (finiteEnergyTerm 13 prefixX13 true)).sum=(2075673600:ℤ):=by decide
theorem source35 : rows35.all sourceCheck=true:=by decide
theorem target35 : rows35.all targetCheck=true:=by decide
end
end KiwiLean.S0047.ThirteenPacked
