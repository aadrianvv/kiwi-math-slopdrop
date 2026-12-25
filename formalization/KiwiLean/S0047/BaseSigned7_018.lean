import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned6_006
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_008
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0648 : CodeSupport 7 [7,5,4,2,2,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0156 | false=>bs5_0157) (by decide +kernel) true
theorem bs7_0649 : CodeSupport 7 [7,5,4,2,2,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0156 | false=>bs5_0157) (by decide +kernel) false
theorem bs7_0650 : CodeSupport 7 [7,5,4,3,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0216 (by decide +kernel)
theorem bs7_0651 : CodeSupport 7 [7,5,4,3,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0217 (by decide +kernel)
theorem bs7_0652 : CodeSupport 7 [7,5,4,4,3,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0226 (by decide +kernel)
theorem bs7_0653 : CodeSupport 7 [7,5,4,4,3,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0227 (by decide +kernel)
theorem bs7_0654 : CodeSupport 7 [7,5,5,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0234 (by decide +kernel)
theorem bs7_0655 : CodeSupport 7 [7,5,5,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0235 (by decide +kernel)
theorem bs7_0656 : CodeSupport 7 [7,5,5,3,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0238 (by decide +kernel)
theorem bs7_0657 : CodeSupport 7 [7,5,5,3,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0239 (by decide +kernel)
theorem bs7_0658 : CodeSupport 7 [7,5,5,4,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0242 (by decide +kernel)
theorem bs7_0659 : CodeSupport 7 [7,5,5,4,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0243 (by decide +kernel)
theorem bs7_0660 : CodeSupport 7 [7,5,5,4,3,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0246 (by decide +kernel)
theorem bs7_0661 : CodeSupport 7 [7,5,5,4,3,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0247 (by decide +kernel)
theorem bs7_0662 : CodeSupport 7 [7,5,5,4,3,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0248 (by decide +kernel)
theorem bs7_0663 : CodeSupport 7 [7,5,5,4,3,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0249 (by decide +kernel)
theorem bs7_0664 : CodeSupport 7 [7,5,5,4,4,3] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0254 (by decide +kernel)
theorem bs7_0665 : CodeSupport 7 [7,5,5,4,4,3] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0255 (by decide +kernel)
theorem bs7_0666 : CodeSupport 7 [7,5,5,5,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0256 (by decide +kernel)
theorem bs7_0667 : CodeSupport 7 [7,5,5,5,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0257 (by decide +kernel)
theorem bs7_0668 : CodeSupport 7 [7,5,5,5,2,2,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0258 (by decide +kernel)
theorem bs7_0669 : CodeSupport 7 [7,5,5,5,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0259 (by decide +kernel)
theorem bs7_0670 : CodeSupport 7 [7,6,2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0267 (by decide +kernel)
theorem bs7_0671 : CodeSupport 7 [7,6,2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0268 (by decide +kernel)
theorem bs7_0672 : CodeSupport 7 [7,6,2,2,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0269 (by decide +kernel)
theorem bs7_0673 : CodeSupport 7 [7,6,2,2,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0270 (by decide +kernel)
theorem bs7_0674 : CodeSupport 7 [7,6,2,2,2,2,2,2,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0109 | false=>bs5_0110) (by decide +kernel) true
theorem bs7_0675 : CodeSupport 7 [7,6,2,2,2,2,2,2,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0109 | false=>bs5_0110) (by decide +kernel) false
theorem bs7_0676 : CodeSupport 7 [7,6,2,2,2,2,2,2,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0111 | false=>bs5_0112) (by decide +kernel) true
theorem bs7_0677 : CodeSupport 7 [7,6,2,2,2,2,2,2,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0111 | false=>bs5_0112) (by decide +kernel) false
theorem bs7_0678 : CodeSupport 7 [7,6,3,2,2,2,2,2,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0154 | false=>bs5_0155) (by decide +kernel) true
theorem bs7_0679 : CodeSupport 7 [7,6,3,2,2,2,2,2,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0154 | false=>bs5_0155) (by decide +kernel) false
theorem bs7_0680 : CodeSupport 7 [7,6,3,3,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0289 (by decide +kernel)
theorem bs7_0681 : CodeSupport 7 [7,6,3,3,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0290 (by decide +kernel)
theorem bs7_0682 : CodeSupport 7 [7,6,3,3,3,3,3] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0299 (by decide +kernel)
theorem bs7_0683 : CodeSupport 7 [7,6,3,3,3,3,3] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0300 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
