import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0612 : CodeSupport 6 [9,6,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0197 (by decide +kernel)
theorem bs6_0613 : CodeSupport 6 [9,6,2,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0199 (by decide +kernel)
theorem bs6_0614 : CodeSupport 6 [9,6,3,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0615 : CodeSupport 6 [9,6,3,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0200 (by decide +kernel)
theorem bs6_0616 : CodeSupport 6 [9,6,4,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0203 (by decide +kernel)
theorem bs6_0617 : CodeSupport 6 [9,7,3,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0202 (by decide +kernel)
theorem bs6_0618 : CodeSupport 6 [9,8,1,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0619 : CodeSupport 6 [9,8,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0200 (by decide +kernel)
theorem bs6_0620 : CodeSupport 6 [9,8,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0621 : CodeSupport 6 [9,8,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0202 (by decide +kernel)
theorem bs6_0622 : CodeSupport 6 [9,8,4] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0623 : CodeSupport 6 [9,8,4] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0204 (by decide +kernel)
theorem bs6_0624 : CodeSupport 6 [9,9,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0625 : CodeSupport 6 [9,9,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0202 (by decide +kernel)
theorem bs6_0626 : CodeSupport 6 [9,9,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0204 (by decide +kernel)
theorem bs6_0627 : CodeSupport 6 [10,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0057 (by decide +kernel)
theorem bs6_0628 : CodeSupport 6 [10,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0028 (by decide +kernel)
theorem bs6_0629 : CodeSupport 6 [10,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0103 (by decide +kernel)
theorem bs6_0630 : CodeSupport 6 [10,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0104 (by decide +kernel)
theorem bs6_0631 : CodeSupport 6 [10,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0105 (by decide +kernel)
theorem bs6_0632 : CodeSupport 6 [10,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0106 (by decide +kernel)
theorem bs6_0633 : CodeSupport 6 [10,2,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0107 (by decide +kernel)
theorem bs6_0634 : CodeSupport 6 [10,2,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0108 (by decide +kernel)
theorem bs6_0635 : CodeSupport 6 [10,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0109 (by decide +kernel)
theorem bs6_0636 : CodeSupport 6 [10,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0110 (by decide +kernel)
theorem bs6_0637 : CodeSupport 6 [10,2,2,2,2,2,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0111 (by decide +kernel)
theorem bs6_0638 : CodeSupport 6 [10,2,2,2,2,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0112 (by decide +kernel)
theorem bs6_0639 : CodeSupport 6 [10,3,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0148 (by decide +kernel)
theorem bs6_0640 : CodeSupport 6 [10,3,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0149 (by decide +kernel)
theorem bs6_0641 : CodeSupport 6 [10,3,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0150 (by decide +kernel)
theorem bs6_0642 : CodeSupport 6 [10,3,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0151 (by decide +kernel)
theorem bs6_0643 : CodeSupport 6 [10,3,2,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0152 (by decide +kernel)
theorem bs6_0644 : CodeSupport 6 [10,3,2,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0153 (by decide +kernel)
theorem bs6_0645 : CodeSupport 6 [10,3,2,2,2,2] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0156 (by decide +kernel)
theorem bs6_0646 : CodeSupport 6 [10,3,2,2,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0157 (by decide +kernel)
theorem bs6_0647 : CodeSupport 6 [10,3,3,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0158 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
