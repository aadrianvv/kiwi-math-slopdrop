import KiwiLean.S0047.Finite13FastData
namespace KiwiLean.S0047.Thirteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows01:List (List ℕ):=[[2,1,1,1,1,1,1,1,1,1,1,1]]
theorem energy01_false : (rows01.map (finiteEnergyTerm 13 prefixX13 false)).sum=(20007955968:ℤ):=by decide
theorem energy01_true : (rows01.map (finiteEnergyTerm 13 prefixX13 true)).sum=(20007955968:ℤ):=by decide
theorem source01 : rows01.all sourceCheck=true:=by decide
theorem target01 : rows01.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Thirteen
