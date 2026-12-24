import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned6_003
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_005
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0612 : CodeSupport 7 [7,4,4,2,2,2,2,2,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0109 | false=>bs5_0110) (by decide +kernel) true
theorem bs7_0613 : CodeSupport 7 [7,4,4,2,2,2,2,2,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0109 | false=>bs5_0110) (by decide +kernel) false
theorem bs7_0614 : CodeSupport 7 [7,4,4,3,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0130 (by decide +kernel)
theorem bs7_0615 : CodeSupport 7 [7,4,4,3,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0131 (by decide +kernel)
theorem bs7_0616 : CodeSupport 7 [7,4,4,4,3,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0169 | false=>bs5_0170) (by decide +kernel) true
theorem bs7_0617 : CodeSupport 7 [7,4,4,4,3,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0169 | false=>bs5_0170) (by decide +kernel) false
theorem bs7_0618 : CodeSupport 7 [7,4,4,4,3,3,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0140 (by decide +kernel)
theorem bs7_0619 : CodeSupport 7 [7,4,4,4,3,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0141 (by decide +kernel)
theorem bs7_0620 : CodeSupport 7 [7,4,4,4,3,3,3] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0142 (by decide +kernel)
theorem bs7_0621 : CodeSupport 7 [7,4,4,4,3,3,3] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0143 (by decide +kernel)
theorem bs7_0622 : CodeSupport 7 [7,4,4,4,4,3,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0146 (by decide +kernel)
theorem bs7_0623 : CodeSupport 7 [7,4,4,4,4,3,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0147 (by decide +kernel)
theorem bs7_0624 : CodeSupport 7 [7,4,4,4,4,3,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0148 (by decide +kernel)
theorem bs7_0625 : CodeSupport 7 [7,4,4,4,4,3,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0149 (by decide +kernel)
theorem bs7_0626 : CodeSupport 7 [7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0154 (by decide +kernel)
theorem bs7_0627 : CodeSupport 7 [7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0155 (by decide +kernel)
theorem bs7_0628 : CodeSupport 7 [7,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0156 (by decide +kernel)
theorem bs7_0629 : CodeSupport 7 [7,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0157 (by decide +kernel)
theorem bs7_0630 : CodeSupport 7 [7,5,2,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0158 (by decide +kernel)
theorem bs7_0631 : CodeSupport 7 [7,5,2,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0159 (by decide +kernel)
theorem bs7_0632 : CodeSupport 7 [7,5,2,2,2,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0164 (by decide +kernel)
theorem bs7_0633 : CodeSupport 7 [7,5,2,2,2,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0165 (by decide +kernel)
theorem bs7_0634 : CodeSupport 7 [7,5,2,2,2,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0166 (by decide +kernel)
theorem bs7_0635 : CodeSupport 7 [7,5,2,2,2,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0167 (by decide +kernel)
theorem bs7_0636 : CodeSupport 7 [7,5,2,2,2,2,2,2,2,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0168 (by decide +kernel)
theorem bs7_0637 : CodeSupport 7 [7,5,2,2,2,2,2,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0169 (by decide +kernel)
theorem bs7_0638 : CodeSupport 7 [7,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0170 (by decide +kernel)
theorem bs7_0639 : CodeSupport 7 [7,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0171 (by decide +kernel)
theorem bs7_0640 : CodeSupport 7 [7,5,3,3,3,3,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0169 | false=>bs5_0170) (by decide +kernel) true
theorem bs7_0641 : CodeSupport 7 [7,5,3,3,3,3,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0169 | false=>bs5_0170) (by decide +kernel) false
theorem bs7_0642 : CodeSupport 7 [7,5,3,3,3,3,3,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0206 (by decide +kernel)
theorem bs7_0643 : CodeSupport 7 [7,5,3,3,3,3,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0207 (by decide +kernel)
theorem bs7_0644 : CodeSupport 7 [7,5,4,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0210 (by decide +kernel)
theorem bs7_0645 : CodeSupport 7 [7,5,4,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0211 (by decide +kernel)
theorem bs7_0646 : CodeSupport 7 [7,5,4,2,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0212 (by decide +kernel)
theorem bs7_0647 : CodeSupport 7 [7,5,4,2,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0213 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
