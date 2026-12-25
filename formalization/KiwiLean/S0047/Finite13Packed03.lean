import KiwiLean.S0047.Finite13PackedData
namespace KiwiLean.S0047.ThirteenPacked
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows22:List (List ℕ):=[[7,2,1,1,1,1],[7,2,2,1,1],[7,2,2,2],[7,3,1,1,1],[7,3,2,1],[7,3,3]]
theorem energy22_false : (rows22.map (finiteEnergyTerm 13 prefixX13 false)).sum=(0:ℤ):=by decide
theorem energy22_true : (rows22.map (finiteEnergyTerm 13 prefixX13 true)).sum=(0:ℤ):=by decide
theorem source22 : rows22.all sourceCheck=true:=by decide
theorem target22 : rows22.all targetCheck=true:=by decide
def rows23:List (List ℕ):=[[7,4,1,1],[7,4,2],[7,5,1]]
theorem energy23_false : (rows23.map (finiteEnergyTerm 13 prefixX13 false)).sum=(0:ℤ):=by decide
theorem energy23_true : (rows23.map (finiteEnergyTerm 13 prefixX13 true)).sum=(0:ℤ):=by decide
theorem source23 : rows23.all sourceCheck=true:=by decide
theorem target23 : rows23.all targetCheck=true:=by decide
def rows24:List (List ℕ):=[[7,6]]
theorem energy24_false : (rows24.map (finiteEnergyTerm 13 prefixX13 false)).sum=(0:ℤ):=by decide
theorem energy24_true : (rows24.map (finiteEnergyTerm 13 prefixX13 true)).sum=(0:ℤ):=by decide
theorem source24 : rows24.all sourceCheck=true:=by decide
theorem target24 : rows24.all targetCheck=true:=by decide
def rows25:List (List ℕ):=[[8,1,1,1,1,1],[8,2,1,1,1],[8,2,2,1],[8,3,1,1]]
theorem energy25_false : (rows25.map (finiteEnergyTerm 13 prefixX13 false)).sum=(0:ℤ):=by decide
theorem energy25_true : (rows25.map (finiteEnergyTerm 13 prefixX13 true)).sum=(0:ℤ):=by decide
theorem source25 : rows25.all sourceCheck=true:=by decide
theorem target25 : rows25.all targetCheck=true:=by decide
def rows26:List (List ℕ):=[[8,3,2],[8,4,1]]
theorem energy26_false : (rows26.map (finiteEnergyTerm 13 prefixX13 false)).sum=(0:ℤ):=by decide
theorem energy26_true : (rows26.map (finiteEnergyTerm 13 prefixX13 true)).sum=(0:ℤ):=by decide
theorem source26 : rows26.all sourceCheck=true:=by decide
theorem target26 : rows26.all targetCheck=true:=by decide
end
end KiwiLean.S0047.ThirteenPacked
