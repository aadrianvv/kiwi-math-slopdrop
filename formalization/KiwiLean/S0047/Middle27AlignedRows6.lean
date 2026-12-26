import KiwiLean.S0047.Middle27AlignedData
namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open Seven
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem aligned1110 : NoUnused (11,10,band1110) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned1111 : NoUnused (11,11,band1111) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned1209 : NoUnused (12,9,band1209) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned1210 : NoUnused (12,10,band1210) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned1211 : NoUnused (12,11,band1211) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned1212 : NoUnused (12,12,band1212) := ⟨by decide +kernel,rowTail_nodup _⟩
#print axioms aligned1110

end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
