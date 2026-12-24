import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0540 : CodeSupport 6 [8,7,2,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0188 (by decide +kernel)
theorem bs6_0541 : CodeSupport 6 [8,7,3,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0542 : CodeSupport 6 [8,7,3,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0190 (by decide +kernel)
theorem bs6_0543 : CodeSupport 6 [8,7,4,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0191 (by decide +kernel)
theorem bs6_0544 : CodeSupport 6 [8,7,5,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0545 : CodeSupport 6 [8,7,5,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0192 (by decide +kernel)
theorem bs6_0546 : CodeSupport 6 [8,8,2,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0547 : CodeSupport 6 [8,8,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0190 (by decide +kernel)
theorem bs6_0548 : CodeSupport 6 [8,8,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0549 : CodeSupport 6 [8,8,3,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0191 (by decide +kernel)
theorem bs6_0550 : CodeSupport 6 [8,8,5] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0551 : CodeSupport 6 [8,8,5] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0192 (by decide +kernel)
theorem bs6_0552 : CodeSupport 6 [9,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0027 (by decide +kernel)
theorem bs6_0553 : CodeSupport 6 [9,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0028 (by decide +kernel)
theorem bs6_0554 : CodeSupport 6 [9,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0057 (by decide +kernel)
theorem bs6_0555 : CodeSupport 6 [9,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0030 (by decide +kernel)
theorem bs6_0556 : CodeSupport 6 [9,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0058 (by decide +kernel)
theorem bs6_0557 : CodeSupport 6 [9,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0059 (by decide +kernel)
theorem bs6_0558 : CodeSupport 6 [9,2,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0060 (by decide +kernel)
theorem bs6_0559 : CodeSupport 6 [9,2,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0061 (by decide +kernel)
theorem bs6_0560 : CodeSupport 6 [9,2,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0033 (by decide +kernel)
theorem bs6_0561 : CodeSupport 6 [9,2,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0034 (by decide +kernel)
theorem bs6_0562 : CodeSupport 6 [9,2,2,2,2,2,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0062 (by decide +kernel)
theorem bs6_0563 : CodeSupport 6 [9,2,2,2,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0063 (by decide +kernel)
theorem bs6_0564 : CodeSupport 6 [9,3,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0103 (by decide +kernel)
theorem bs6_0565 : CodeSupport 6 [9,3,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0104 (by decide +kernel)
theorem bs6_0566 : CodeSupport 6 [9,3,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0105 (by decide +kernel)
theorem bs6_0567 : CodeSupport 6 [9,3,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0106 (by decide +kernel)
theorem bs6_0568 : CodeSupport 6 [9,3,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0107 (by decide +kernel)
theorem bs6_0569 : CodeSupport 6 [9,3,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0108 (by decide +kernel)
theorem bs6_0570 : CodeSupport 6 [9,3,2,2,2,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0109 (by decide +kernel)
theorem bs6_0571 : CodeSupport 6 [9,3,2,2,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0110 (by decide +kernel)
theorem bs6_0572 : CodeSupport 6 [9,3,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0113 (by decide +kernel)
theorem bs6_0573 : CodeSupport 6 [9,3,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0114 (by decide +kernel)
theorem bs6_0574 : CodeSupport 6 [9,3,3,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0115 (by decide +kernel)
theorem bs6_0575 : CodeSupport 6 [9,3,3,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0116 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
