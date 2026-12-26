import KiwiLean.S0047.Middle27AlignedData
namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open Seven
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem aligned201 : NoUnused (2,1,band201) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned202 : NoUnused (2,2,band202) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned301 : NoUnused (3,1,band301) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned302 : NoUnused (3,2,band302) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned303 : NoUnused (3,3,band303) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned401 : NoUnused (4,1,band401) := ⟨by decide +kernel,rowTail_nodup _⟩
#print axioms aligned201

end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
