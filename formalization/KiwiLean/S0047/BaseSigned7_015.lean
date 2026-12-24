import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned6_000
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0540 : CodeSupport 7 [6,6,6,6,3,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) true
theorem bs7_0541 : CodeSupport 7 [6,6,6,6,3,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0146 | false=>bs5_0147) (by decide +kernel) false
theorem bs7_0542 : CodeSupport 7 [7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0000 (by decide +kernel)
theorem bs7_0543 : CodeSupport 7 [7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0001 (by decide +kernel)
theorem bs7_0544 : CodeSupport 7 [7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0002 (by decide +kernel)
theorem bs7_0545 : CodeSupport 7 [7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0003 (by decide +kernel)
theorem bs7_0546 : CodeSupport 7 [7,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0004 (by decide +kernel)
theorem bs7_0547 : CodeSupport 7 [7,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0005 (by decide +kernel)
theorem bs7_0548 : CodeSupport 7 [7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0006 (by decide +kernel)
theorem bs7_0549 : CodeSupport 7 [7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0007 (by decide +kernel)
theorem bs7_0550 : CodeSupport 7 [7,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0008 (by decide +kernel)
theorem bs7_0551 : CodeSupport 7 [7,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0009 (by decide +kernel)
theorem bs7_0552 : CodeSupport 7 [7,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0010 (by decide +kernel)
theorem bs7_0553 : CodeSupport 7 [7,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0011 (by decide +kernel)
theorem bs7_0554 : CodeSupport 7 [7,2,2,2,2,2,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0012 (by decide +kernel)
theorem bs7_0555 : CodeSupport 7 [7,2,2,2,2,2,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0013 (by decide +kernel)
theorem bs7_0556 : CodeSupport 7 [7,2,2,2,2,2,2,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0014 (by decide +kernel)
theorem bs7_0557 : CodeSupport 7 [7,2,2,2,2,2,2,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0015 (by decide +kernel)
theorem bs7_0558 : CodeSupport 7 [7,2,2,2,2,2,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0016 (by decide +kernel)
theorem bs7_0559 : CodeSupport 7 [7,2,2,2,2,2,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0017 (by decide +kernel)
theorem bs7_0560 : CodeSupport 7 [7,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0018 (by decide +kernel)
theorem bs7_0561 : CodeSupport 7 [7,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0019 (by decide +kernel)
theorem bs7_0562 : CodeSupport 7 [7,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0020 (by decide +kernel)
theorem bs7_0563 : CodeSupport 7 [7,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0021 (by decide +kernel)
theorem bs7_0564 : CodeSupport 7 [7,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0024 (by decide +kernel)
theorem bs7_0565 : CodeSupport 7 [7,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0025 (by decide +kernel)
theorem bs7_0566 : CodeSupport 7 [7,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0026 (by decide +kernel)
theorem bs7_0567 : CodeSupport 7 [7,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0027 (by decide +kernel)
theorem bs7_0568 : CodeSupport 7 [7,3,2,2,2,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0028 (by decide +kernel)
theorem bs7_0569 : CodeSupport 7 [7,3,2,2,2,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0029 (by decide +kernel)
theorem bs7_0570 : CodeSupport 7 [7,3,2,2,2,2,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0034 (by decide +kernel)
theorem bs7_0571 : CodeSupport 7 [7,3,2,2,2,2,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0035 (by decide +kernel)
theorem bs7_0572 : CodeSupport 7 [7,3,2,2,2,2,2,2,2,2,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0036 (by decide +kernel)
theorem bs7_0573 : CodeSupport 7 [7,3,2,2,2,2,2,2,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0037 (by decide +kernel)
theorem bs7_0574 : CodeSupport 7 [7,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0038 (by decide +kernel)
theorem bs7_0575 : CodeSupport 7 [7,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0039 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
