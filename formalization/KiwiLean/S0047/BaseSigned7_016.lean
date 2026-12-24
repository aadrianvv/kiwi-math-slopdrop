import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_003
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0576 : CodeSupport 7 [7,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0040 (by decide +kernel)
theorem bs7_0577 : CodeSupport 7 [7,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0041 (by decide +kernel)
theorem bs7_0578 : CodeSupport 7 [7,3,3,2,2,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0042 (by decide +kernel)
theorem bs7_0579 : CodeSupport 7 [7,3,3,2,2,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0043 (by decide +kernel)
theorem bs7_0580 : CodeSupport 7 [7,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0052 (by decide +kernel)
theorem bs7_0581 : CodeSupport 7 [7,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0053 (by decide +kernel)
theorem bs7_0582 : CodeSupport 7 [7,3,3,3,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0056 (by decide +kernel)
theorem bs7_0583 : CodeSupport 7 [7,3,3,3,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0057 (by decide +kernel)
theorem bs7_0584 : CodeSupport 7 [7,3,3,3,3,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0064 (by decide +kernel)
theorem bs7_0585 : CodeSupport 7 [7,3,3,3,3,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0065 (by decide +kernel)
theorem bs7_0586 : CodeSupport 7 [7,3,3,3,3,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0070 (by decide +kernel)
theorem bs7_0587 : CodeSupport 7 [7,3,3,3,3,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0071 (by decide +kernel)
theorem bs7_0588 : CodeSupport 7 [7,3,3,3,3,3,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0072 (by decide +kernel)
theorem bs7_0589 : CodeSupport 7 [7,3,3,3,3,3,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0073 (by decide +kernel)
theorem bs7_0590 : CodeSupport 7 [7,3,3,3,3,3,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0119 | false=>bs5_0120) (by decide +kernel) true
theorem bs7_0591 : CodeSupport 7 [7,3,3,3,3,3,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0119 | false=>bs5_0120) (by decide +kernel) false
theorem bs7_0592 : CodeSupport 7 [7,3,3,3,3,3,3,3] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0124 | false=>bs5_0125) (by decide +kernel) true
theorem bs7_0593 : CodeSupport 7 [7,3,3,3,3,3,3,3] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0124 | false=>bs5_0125) (by decide +kernel) false
theorem bs7_0594 : CodeSupport 7 [7,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0074 (by decide +kernel)
theorem bs7_0595 : CodeSupport 7 [7,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0075 (by decide +kernel)
theorem bs7_0596 : CodeSupport 7 [7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0078 (by decide +kernel)
theorem bs7_0597 : CodeSupport 7 [7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0079 (by decide +kernel)
theorem bs7_0598 : CodeSupport 7 [7,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0080 (by decide +kernel)
theorem bs7_0599 : CodeSupport 7 [7,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0081 (by decide +kernel)
theorem bs7_0600 : CodeSupport 7 [7,4,2,2,2,2,2,2,2,2,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0090 (by decide +kernel)
theorem bs7_0601 : CodeSupport 7 [7,4,2,2,2,2,2,2,2,2,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0091 (by decide +kernel)
theorem bs7_0602 : CodeSupport 7 [7,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0092 (by decide +kernel)
theorem bs7_0603 : CodeSupport 7 [7,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0093 (by decide +kernel)
theorem bs7_0604 : CodeSupport 7 [7,4,3,3,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0106 (by decide +kernel)
theorem bs7_0605 : CodeSupport 7 [7,4,3,3,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0107 (by decide +kernel)
theorem bs7_0606 : CodeSupport 7 [7,4,3,3,3,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0116 (by decide +kernel)
theorem bs7_0607 : CodeSupport 7 [7,4,3,3,3,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0117 (by decide +kernel)
theorem bs7_0608 : CodeSupport 7 [7,4,3,3,3,3,3,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0164 | false=>bs5_0165) (by decide +kernel) true
theorem bs7_0609 : CodeSupport 7 [7,4,3,3,3,3,3,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0164 | false=>bs5_0165) (by decide +kernel) false
theorem bs7_0610 : CodeSupport 7 [7,4,4,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0128 (by decide +kernel)
theorem bs7_0611 : CodeSupport 7 [7,4,4,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0129 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
