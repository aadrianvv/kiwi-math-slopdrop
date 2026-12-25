import KiwiLean.S0047.Finite13PackedData
namespace KiwiLean.S0047.ThirteenPacked
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows07:List (List ℕ):=[[3,1,1,1,1,1,1,1,1,1,1]]
theorem energy07_false : (rows07.map (finiteEnergyTerm 13 prefixX13 false)).sum=(23144336703488:ℤ):=by decide
theorem energy07_true : (rows07.map (finiteEnergyTerm 13 prefixX13 true)).sum=(22938610286592:ℤ):=by decide
theorem source07 : rows07.all sourceCheck=true:=by decide
theorem target07 : rows07.all targetCheck=true:=by decide
def rows08:List (List ℕ):=[[3,2,1,1,1,1,1,1,1,1],[3,2,2,1,1,1,1,1,1]]
theorem energy08_false : (rows08.map (finiteEnergyTerm 13 prefixX13 false)).sum=(785988403200:ℤ):=by decide
theorem energy08_true : (rows08.map (finiteEnergyTerm 13 prefixX13 true)).sum=(124724920320:ℤ):=by decide
theorem source08 : rows08.all sourceCheck=true:=by decide
theorem target08 : rows08.all targetCheck=true:=by decide
def rows09:List (List ℕ):=[[3,2,2,2,1,1,1,1],[3,2,2,2,2,1,1],[3,2,2,2,2,2]]
theorem energy09_false : (rows09.map (finiteEnergyTerm 13 prefixX13 false)).sum=(1012559708160:ℤ):=by decide
theorem energy09_true : (rows09.map (finiteEnergyTerm 13 prefixX13 true)).sum=(1012559708160:ℤ):=by decide
theorem source09 : rows09.all sourceCheck=true:=by decide
theorem target09 : rows09.all targetCheck=true:=by decide
def rows10:List (List ℕ):=[[3,3,1,1,1,1,1,1,1],[3,3,2,1,1,1,1,1],[3,3,2,2,1,1,1],[3,3,2,2,2,1],[3,3,3,1,1,1,1],[3,3,3,2,1,1]]
theorem energy10_false : (rows10.map (finiteEnergyTerm 13 prefixX13 false)).sum=(66785438720:ℤ):=by decide
theorem energy10_true : (rows10.map (finiteEnergyTerm 13 prefixX13 true)).sum=(47432985600:ℤ):=by decide
theorem source10 : rows10.all sourceCheck=true:=by decide
theorem target10 : rows10.all targetCheck=true:=by decide
def rows11:List (List ℕ):=[[3,3,3,2,2],[3,3,3,3,1]]
theorem energy11_false : (rows11.map (finiteEnergyTerm 13 prefixX13 false)).sum=(1934732800:ℤ):=by decide
theorem energy11_true : (rows11.map (finiteEnergyTerm 13 prefixX13 true)).sum=(807206400:ℤ):=by decide
theorem source11 : rows11.all sourceCheck=true:=by decide
theorem target11 : rows11.all targetCheck=true:=by decide
end
end KiwiLean.S0047.ThirteenPacked
