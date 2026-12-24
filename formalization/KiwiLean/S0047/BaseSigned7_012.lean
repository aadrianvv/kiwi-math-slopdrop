import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0432 : CodeSupport 7 [6,4,2,2,2,2,2,2,2,2,2] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0433 : CodeSupport 7 [6,4,2,2,2,2,2,2,2,2,2] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0434 : CodeSupport 7 [6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0435 : CodeSupport 7 [6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0436 : CodeSupport 7 [6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0437 : CodeSupport 7 [6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0438 : CodeSupport 7 [6,4,3,3,3,2,2,2,1,1,1] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0439 : CodeSupport 7 [6,4,3,3,3,2,2,2,1,1,1] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0440 : CodeSupport 7 [6,4,3,3,3,3,2,2,1,1] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0441 : CodeSupport 7 [6,4,3,3,3,3,2,2,1,1] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0442 : CodeSupport 7 [6,4,3,3,3,3,3,3] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0124 | false=>bs5_0125) (by decide +kernel) true
theorem bs7_0443 : CodeSupport 7 [6,4,3,3,3,3,3,3] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0124 | false=>bs5_0125) (by decide +kernel) false
theorem bs7_0444 : CodeSupport 7 [6,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0445 : CodeSupport 7 [6,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0446 : CodeSupport 7 [6,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0447 : CodeSupport 7 [6,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0448 : CodeSupport 7 [6,4,4,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0449 : CodeSupport 7 [6,4,4,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0450 : CodeSupport 7 [6,4,4,2,2,2,2,2,2,2] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0451 : CodeSupport 7 [6,4,4,2,2,2,2,2,2,2] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0452 : CodeSupport 7 [6,4,4,3,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0453 : CodeSupport 7 [6,4,4,3,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0454 : CodeSupport 7 [6,4,4,3,3,2,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0455 : CodeSupport 7 [6,4,4,3,3,2,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0456 : CodeSupport 7 [6,4,4,4,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0457 : CodeSupport 7 [6,4,4,4,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0458 : CodeSupport 7 [6,4,4,4,2,2,2,2,2] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0459 : CodeSupport 7 [6,4,4,4,2,2,2,2,2] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0460 : CodeSupport 7 [6,4,4,4,3,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) true
theorem bs7_0461 : CodeSupport 7 [6,4,4,4,3,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) false
theorem bs7_0462 : CodeSupport 7 [6,4,4,4,3,2,2,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0128 | false=>bs5_0129) (by decide +kernel) true
theorem bs7_0463 : CodeSupport 7 [6,4,4,4,3,2,2,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0128 | false=>bs5_0129) (by decide +kernel) false
theorem bs7_0464 : CodeSupport 7 [6,4,4,4,3,3,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0132 | false=>bs5_0133) (by decide +kernel) true
theorem bs7_0465 : CodeSupport 7 [6,4,4,4,3,3,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0132 | false=>bs5_0133) (by decide +kernel) false
theorem bs7_0466 : CodeSupport 7 [6,4,4,4,4,2,2,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0130 | false=>bs5_0131) (by decide +kernel) true
theorem bs7_0467 : CodeSupport 7 [6,4,4,4,4,2,2,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0130 | false=>bs5_0131) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
