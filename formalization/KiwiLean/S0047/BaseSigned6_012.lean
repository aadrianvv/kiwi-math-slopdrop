import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0432 : CodeSupport 6 [7,5,5,4] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0145 (by decide +kernel)
theorem bs6_0433 : CodeSupport 6 [7,6,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0148 (by decide +kernel)
theorem bs6_0434 : CodeSupport 6 [7,6,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0149 (by decide +kernel)
theorem bs6_0435 : CodeSupport 6 [7,6,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0150 (by decide +kernel)
theorem bs6_0436 : CodeSupport 6 [7,6,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0151 (by decide +kernel)
theorem bs6_0437 : CodeSupport 6 [7,6,2,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0152 (by decide +kernel)
theorem bs6_0438 : CodeSupport 6 [7,6,2,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0153 (by decide +kernel)
theorem bs6_0439 : CodeSupport 6 [7,6,3,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0158 (by decide +kernel)
theorem bs6_0440 : CodeSupport 6 [7,6,3,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0159 (by decide +kernel)
theorem bs6_0441 : CodeSupport 6 [7,6,4,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0168 (by decide +kernel)
theorem bs6_0442 : CodeSupport 6 [7,6,4,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0170 (by decide +kernel)
theorem bs6_0443 : CodeSupport 6 [7,6,5,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0444 : CodeSupport 6 [7,6,5,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0172 (by decide +kernel)
theorem bs6_0445 : CodeSupport 6 [7,7,3,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0166 (by decide +kernel)
theorem bs6_0446 : CodeSupport 6 [7,7,3,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0167 (by decide +kernel)
theorem bs6_0447 : CodeSupport 6 [7,7,5,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0448 : CodeSupport 6 [7,7,5,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0174 (by decide +kernel)
theorem bs6_0449 : CodeSupport 6 [7,7,5,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0175 (by decide +kernel)
theorem bs6_0450 : CodeSupport 6 [8,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0011 (by decide +kernel)
theorem bs6_0451 : CodeSupport 6 [8,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0012 (by decide +kernel)
theorem bs6_0452 : CodeSupport 6 [8,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0027 (by decide +kernel)
theorem bs6_0453 : CodeSupport 6 [8,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0028 (by decide +kernel)
theorem bs6_0454 : CodeSupport 6 [8,2,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0029 (by decide +kernel)
theorem bs6_0455 : CodeSupport 6 [8,2,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0030 (by decide +kernel)
theorem bs6_0456 : CodeSupport 6 [8,2,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0031 (by decide +kernel)
theorem bs6_0457 : CodeSupport 6 [8,2,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0032 (by decide +kernel)
theorem bs6_0458 : CodeSupport 6 [8,2,2,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0033 (by decide +kernel)
theorem bs6_0459 : CodeSupport 6 [8,2,2,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0034 (by decide +kernel)
theorem bs6_0460 : CodeSupport 6 [8,2,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0019 (by decide +kernel)
theorem bs6_0461 : CodeSupport 6 [8,2,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0020 (by decide +kernel)
theorem bs6_0462 : CodeSupport 6 [8,3,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0057 (by decide +kernel)
theorem bs6_0463 : CodeSupport 6 [8,3,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0030 (by decide +kernel)
theorem bs6_0464 : CodeSupport 6 [8,3,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0058 (by decide +kernel)
theorem bs6_0465 : CodeSupport 6 [8,3,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0059 (by decide +kernel)
theorem bs6_0466 : CodeSupport 6 [8,3,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0060 (by decide +kernel)
theorem bs6_0467 : CodeSupport 6 [8,3,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0061 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
