import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0468 : CodeSupport 7 [6,4,4,4,4,3,3] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0134 | false=>bs5_0135) (by decide +kernel) true
theorem bs7_0469 : CodeSupport 7 [6,4,4,4,4,3,3] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0134 | false=>bs5_0135) (by decide +kernel) false
theorem bs7_0470 : CodeSupport 7 [6,5,2,2,2,2,2,2,2,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0019 | false=>bs5_0020) (by decide +kernel) true
theorem bs7_0471 : CodeSupport 7 [6,5,2,2,2,2,2,2,2,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0019 | false=>bs5_0020) (by decide +kernel) false
theorem bs7_0472 : CodeSupport 7 [6,5,4,3,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0473 : CodeSupport 7 [6,5,4,3,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0474 : CodeSupport 7 [6,5,4,3,2,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0119 | false=>bs5_0120) (by decide +kernel) true
theorem bs7_0475 : CodeSupport 7 [6,5,4,3,2,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0119 | false=>bs5_0120) (by decide +kernel) false
theorem bs7_0476 : CodeSupport 7 [6,5,4,3,3,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) true
theorem bs7_0477 : CodeSupport 7 [6,5,4,3,3,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) false
theorem bs7_0478 : CodeSupport 7 [6,5,4,4,3,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0126 | false=>bs5_0127) (by decide +kernel) true
theorem bs7_0479 : CodeSupport 7 [6,5,4,4,3,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0126 | false=>bs5_0127) (by decide +kernel) false
theorem bs7_0480 : CodeSupport 7 [6,5,4,4,3,2,2,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0138 | false=>bs5_0139) (by decide +kernel) true
theorem bs7_0481 : CodeSupport 7 [6,5,4,4,3,2,2,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0138 | false=>bs5_0139) (by decide +kernel) false
theorem bs7_0482 : CodeSupport 7 [6,5,4,4,3,3,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0138 | false=>bs5_0139) (by decide +kernel) true
theorem bs7_0483 : CodeSupport 7 [6,5,4,4,3,3,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0138 | false=>bs5_0139) (by decide +kernel) false
theorem bs7_0484 : CodeSupport 7 [6,5,4,4,4,3,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0144 | false=>bs5_0145) (by decide +kernel) true
theorem bs7_0485 : CodeSupport 7 [6,5,4,4,4,3,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0144 | false=>bs5_0145) (by decide +kernel) false
theorem bs7_0486 : CodeSupport 7 [6,5,4,4,4,4,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0144 | false=>bs5_0145) (by decide +kernel) true
theorem bs7_0487 : CodeSupport 7 [6,5,4,4,4,4,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0144 | false=>bs5_0145) (by decide +kernel) false
theorem bs7_0488 : CodeSupport 7 [6,5,5,2,2,2,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) true
theorem bs7_0489 : CodeSupport 7 [6,5,5,2,2,2,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) false
theorem bs7_0490 : CodeSupport 7 [6,5,5,3,1,1,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0105 | false=>bs5_0106) (by decide +kernel) true
theorem bs7_0491 : CodeSupport 7 [6,5,5,3,1,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0105 | false=>bs5_0106) (by decide +kernel) false
theorem bs7_0492 : CodeSupport 7 [6,5,5,3,2,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) true
theorem bs7_0493 : CodeSupport 7 [6,5,5,3,2,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) false
theorem bs7_0494 : CodeSupport 7 [6,5,5,4,1,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) true
theorem bs7_0495 : CodeSupport 7 [6,5,5,4,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) false
theorem bs7_0496 : CodeSupport 7 [6,5,5,4,3,2,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0142 | false=>bs5_0143) (by decide +kernel) true
theorem bs7_0497 : CodeSupport 7 [6,5,5,4,3,2,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0142 | false=>bs5_0143) (by decide +kernel) false
theorem bs7_0498 : CodeSupport 7 [6,5,5,4,3,3,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0144 | false=>bs5_0145) (by decide +kernel) true
theorem bs7_0499 : CodeSupport 7 [6,5,5,4,3,3,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0144 | false=>bs5_0145) (by decide +kernel) false
theorem bs7_0500 : CodeSupport 7 [6,5,5,4,4,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0144 | false=>bs5_0145) (by decide +kernel) true
theorem bs7_0501 : CodeSupport 7 [6,5,5,4,4,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0144 | false=>bs5_0145) (by decide +kernel) false
theorem bs7_0502 : CodeSupport 7 [6,5,5,5,4,3] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0144 | false=>bs5_0145) (by decide +kernel) true
theorem bs7_0503 : CodeSupport 7 [6,5,5,5,4,3] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0144 | false=>bs5_0145) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
