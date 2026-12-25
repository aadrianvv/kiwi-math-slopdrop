import KiwiLean.S0047.Finite13PackedData
namespace KiwiLean.S0047.ThirteenPacked
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows27:List (List ℕ):=[[8,5]]
theorem energy27_false : (rows27.map (finiteEnergyTerm 13 prefixX13 false)).sum=(0:ℤ):=by decide
theorem energy27_true : (rows27.map (finiteEnergyTerm 13 prefixX13 true)).sum=(0:ℤ):=by decide
theorem source27 : rows27.all sourceCheck=true:=by decide
theorem target27 : rows27.all targetCheck=true:=by decide
def rows28:List (List ℕ):=[[9,1,1,1,1],[9,2,1,1]]
theorem energy28_false : (rows28.map (finiteEnergyTerm 13 prefixX13 false)).sum=(807206400:ℤ):=by decide
theorem energy28_true : (rows28.map (finiteEnergyTerm 13 prefixX13 true)).sum=(1729728000:ℤ):=by decide
theorem source28 : rows28.all sourceCheck=true:=by decide
theorem target28 : rows28.all targetCheck=true:=by decide
def rows29:List (List ℕ):=[[9,2,2],[9,3,1]]
theorem energy29_false : (rows29.map (finiteEnergyTerm 13 prefixX13 false)).sum=(1268467200:ℤ):=by decide
theorem energy29_true : (rows29.map (finiteEnergyTerm 13 prefixX13 true)).sum=(3113510400:ℤ):=by decide
theorem source29 : rows29.all sourceCheck=true:=by decide
theorem target29 : rows29.all targetCheck=true:=by decide
def rows30:List (List ℕ):=[[9,4]]
theorem energy30_false : (rows30.map (finiteEnergyTerm 13 prefixX13 false)).sum=(691891200:ℤ):=by decide
theorem energy30_true : (rows30.map (finiteEnergyTerm 13 prefixX13 true)).sum=(691891200:ℤ):=by decide
theorem source30 : rows30.all sourceCheck=true:=by decide
theorem target30 : rows30.all targetCheck=true:=by decide
def rows31:List (List ℕ):=[[10,1,1,1]]
theorem energy31_false : (rows31.map (finiteEnergyTerm 13 prefixX13 false)).sum=(1660538880:ℤ):=by decide
theorem energy31_true : (rows31.map (finiteEnergyTerm 13 prefixX13 true)).sum=(1660538880:ℤ):=by decide
theorem source31 : rows31.all sourceCheck=true:=by decide
theorem target31 : rows31.all targetCheck=true:=by decide
end
end KiwiLean.S0047.ThirteenPacked
