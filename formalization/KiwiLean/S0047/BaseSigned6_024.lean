import KiwiLean.S0047.BaseSigned5_006
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0864 : CodeSupport 6 [18,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0217 (by decide +kernel)
theorem bs6_0865 : CodeSupport 6 [19,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0866 : CodeSupport 6 [19,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0217 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
