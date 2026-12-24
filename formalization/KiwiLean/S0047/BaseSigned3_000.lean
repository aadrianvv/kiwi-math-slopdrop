import KiwiLean.S0047.BaseSigned2_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs3_0000 : CodeSupport 3 [1,1,1,1,1,1] true :=
  columnCode (m:=3) (by decide) (by decide +kernel) (by decide +kernel)
theorem bs3_0001 : CodeSupport 3 [3,1,1,1] false :=
  horizontalCode (m:=2) (by decide +kernel) bs2_0000 (by decide +kernel)
theorem bs3_0002 : CodeSupport 3 [4,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs3_0003 : CodeSupport 3 [4,1,1] false :=
  horizontalCode (m:=2) (by decide +kernel) bs2_0000 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
