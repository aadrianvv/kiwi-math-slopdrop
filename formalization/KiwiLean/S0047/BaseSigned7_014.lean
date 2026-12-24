import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0504 : CodeSupport 7 [6,6,3,3,3,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) true
theorem bs7_0505 : CodeSupport 7 [6,6,3,3,3,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) false
theorem bs7_0506 : CodeSupport 7 [6,6,3,3,3,3,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0140 | false=>bs5_0141) (by decide +kernel) true
theorem bs7_0507 : CodeSupport 7 [6,6,3,3,3,3,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0140 | false=>bs5_0141) (by decide +kernel) false
theorem bs7_0508 : CodeSupport 7 [6,6,3,3,3,3,3,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0142 | false=>bs5_0143) (by decide +kernel) true
theorem bs7_0509 : CodeSupport 7 [6,6,3,3,3,3,3,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0142 | false=>bs5_0143) (by decide +kernel) false
theorem bs7_0510 : CodeSupport 7 [6,6,4,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0029 | false=>bs5_0030) (by decide +kernel) true
theorem bs7_0511 : CodeSupport 7 [6,6,4,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0029 | false=>bs5_0030) (by decide +kernel) false
theorem bs7_0512 : CodeSupport 7 [6,6,4,2,2,2,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) true
theorem bs7_0513 : CodeSupport 7 [6,6,4,2,2,2,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0113 | false=>bs5_0114) (by decide +kernel) false
theorem bs7_0514 : CodeSupport 7 [6,6,4,3,3,3,3] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) true
theorem bs7_0515 : CodeSupport 7 [6,6,4,3,3,3,3] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) false
theorem bs7_0516 : CodeSupport 7 [6,6,5,1,1,1,1,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0103 | false=>bs5_0104) (by decide +kernel) true
theorem bs7_0517 : CodeSupport 7 [6,6,5,1,1,1,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0103 | false=>bs5_0104) (by decide +kernel) false
theorem bs7_0518 : CodeSupport 7 [6,6,5,2,1,1,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0105 | false=>bs5_0106) (by decide +kernel) true
theorem bs7_0519 : CodeSupport 7 [6,6,5,2,1,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0105 | false=>bs5_0106) (by decide +kernel) false
theorem bs7_0520 : CodeSupport 7 [6,6,5,3,2,2,2,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0138 | false=>bs5_0139) (by decide +kernel) true
theorem bs7_0521 : CodeSupport 7 [6,6,5,3,2,2,2,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0138 | false=>bs5_0139) (by decide +kernel) false
theorem bs7_0522 : CodeSupport 7 [6,6,5,3,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0140 | false=>bs5_0141) (by decide +kernel) true
theorem bs7_0523 : CodeSupport 7 [6,6,5,3,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0140 | false=>bs5_0141) (by decide +kernel) false
theorem bs7_0524 : CodeSupport 7 [6,6,5,3,3,3,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) true
theorem bs7_0525 : CodeSupport 7 [6,6,5,3,3,3,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) false
theorem bs7_0526 : CodeSupport 7 [6,6,5,4,4,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) true
theorem bs7_0527 : CodeSupport 7 [6,6,5,4,4,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) false
theorem bs7_0528 : CodeSupport 7 [6,6,5,5,4,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) true
theorem bs7_0529 : CodeSupport 7 [6,6,5,5,4,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) false
theorem bs7_0530 : CodeSupport 7 [6,6,6,1,1,1,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0105 | false=>bs5_0106) (by decide +kernel) true
theorem bs7_0531 : CodeSupport 7 [6,6,6,1,1,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0105 | false=>bs5_0106) (by decide +kernel) false
theorem bs7_0532 : CodeSupport 7 [6,6,6,3,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0126 | false=>bs5_0127) (by decide +kernel) true
theorem bs7_0533 : CodeSupport 7 [6,6,6,3,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0126 | false=>bs5_0127) (by decide +kernel) false
theorem bs7_0534 : CodeSupport 7 [6,6,6,4,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) true
theorem bs7_0535 : CodeSupport 7 [6,6,6,4,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) false
theorem bs7_0536 : CodeSupport 7 [6,6,6,4,3,3] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) true
theorem bs7_0537 : CodeSupport 7 [6,6,6,4,3,3] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) false
theorem bs7_0538 : CodeSupport 7 [6,6,6,5,3,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) true
theorem bs7_0539 : CodeSupport 7 [6,6,6,5,3,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
