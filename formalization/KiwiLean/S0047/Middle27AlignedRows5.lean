import KiwiLean.S0047.Middle27AlignedData
namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open Seven
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem aligned1007 : NoUnused (10,7,band1007) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned1008 : NoUnused (10,8,band1008) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned1009 : NoUnused (10,9,band1009) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned1010 : NoUnused (10,10,band1010) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned1108 : NoUnused (11,8,band1108) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned1109 : NoUnused (11,9,band1109) := ⟨by decide +kernel,rowTail_nodup _⟩
#print axioms aligned1007

end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
