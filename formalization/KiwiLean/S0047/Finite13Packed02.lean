import KiwiLean.S0047.Finite13PackedData
namespace KiwiLean.S0047.ThirteenPacked
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows17:List (List ℕ):=[[5,3,2,2,1],[5,3,3,1,1],[5,3,3,2],[5,4,1,1,1,1],[5,4,2,1,1],[5,4,2,2]]
theorem energy17_false : (rows17.map (finiteEnergyTerm 13 prefixX13 false)).sum=(8787018240:ℤ):=by decide
theorem energy17_true : (rows17.map (finiteEnergyTerm 13 prefixX13 true)).sum=(11554583040:ℤ):=by decide
theorem source17 : rows17.all sourceCheck=true:=by decide
theorem target17 : rows17.all targetCheck=true:=by decide
def rows18:List (List ℕ):=[[5,4,3,1],[5,4,4],[5,5,1,1,1],[5,5,2,1],[5,5,3]]
theorem energy18_false : (rows18.map (finiteEnergyTerm 13 prefixX13 false)).sum=(12371014656:ℤ):=by decide
theorem energy18_true : (rows18.map (finiteEnergyTerm 13 prefixX13 true)).sum=(8385721344:ℤ):=by decide
theorem source18 : rows18.all sourceCheck=true:=by decide
theorem target18 : rows18.all targetCheck=true:=by decide
def rows19:List (List ℕ):=[[6,1,1,1,1,1,1,1],[6,2,1,1,1,1,1],[6,2,2,1,1,1],[6,2,2,2,1],[6,3,1,1,1,1],[6,3,2,1,1]]
theorem energy19_false : (rows19.map (finiteEnergyTerm 13 prefixX13 false)).sum=(188517288960:ℤ):=by decide
theorem energy19_true : (rows19.map (finiteEnergyTerm 13 prefixX13 true)).sum=(80028748800:ℤ):=by decide
theorem source19 : rows19.all sourceCheck=true:=by decide
theorem target19 : rows19.all targetCheck=true:=by decide
def rows20:List (List ℕ):=[[6,3,2,2],[6,3,3,1],[6,4,1,1,1],[6,4,2,1],[6,4,3],[6,5,1,1]]
theorem energy20_false : (rows20.map (finiteEnergyTerm 13 prefixX13 false)).sum=(5489003520:ℤ):=by decide
theorem energy20_true : (rows20.map (finiteEnergyTerm 13 prefixX13 true)).sum=(5489003520:ℤ):=by decide
theorem source20 : rows20.all sourceCheck=true:=by decide
theorem target20 : rows20.all targetCheck=true:=by decide
def rows21:List (List ℕ):=[[6,5,2],[6,6,1],[7,1,1,1,1,1,1]]
theorem energy21_false : (rows21.map (finiteEnergyTerm 13 prefixX13 false)).sum=(761080320:ℤ):=by decide
theorem energy21_true : (rows21.map (finiteEnergyTerm 13 prefixX13 true)).sum=(6849722880:ℤ):=by decide
theorem source21 : rows21.all sourceCheck=true:=by decide
theorem target21 : rows21.all targetCheck=true:=by decide
end
end KiwiLean.S0047.ThirteenPacked
