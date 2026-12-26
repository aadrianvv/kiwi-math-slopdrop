import KiwiLean.S0047.Middle27AlignedData
namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open Seven
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem aligned402 : NoUnused (4,2,band402) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned403 : NoUnused (4,3,band403) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned404 : NoUnused (4,4,band404) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned501 : NoUnused (5,1,band501) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned502 : NoUnused (5,2,band502) := ⟨by decide +kernel,rowTail_nodup _⟩
theorem aligned503 : NoUnused (5,3,band503) := ⟨by decide +kernel,rowTail_nodup _⟩
#print axioms aligned402

end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
