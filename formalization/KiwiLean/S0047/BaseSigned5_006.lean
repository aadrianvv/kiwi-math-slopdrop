import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs5_0216 : CodeSupport 5 [12,2,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)
theorem bs5_0217 : CodeSupport 5 [13,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
