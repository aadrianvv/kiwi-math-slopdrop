import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.BaseSigned6_011
import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0720 : CodeSupport 7 [7,7,3,3,3,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0383 (by decide +kernel)
theorem bs7_0721 : CodeSupport 7 [7,7,3,3,3,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0384 (by decide +kernel)
theorem bs7_0722 : CodeSupport 7 [7,7,4,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0391 (by decide +kernel)
theorem bs7_0723 : CodeSupport 7 [7,7,4,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0392 (by decide +kernel)
theorem bs7_0724 : CodeSupport 7 [7,7,4,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0393 (by decide +kernel)
theorem bs7_0725 : CodeSupport 7 [7,7,4,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0394 (by decide +kernel)
theorem bs7_0726 : CodeSupport 7 [7,7,4,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0395 (by decide +kernel)
theorem bs7_0727 : CodeSupport 7 [7,7,4,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0396 (by decide +kernel)
theorem bs7_0728 : CodeSupport 7 [7,7,4,2,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0169 | false=>bs5_0170) (by decide +kernel) true
theorem bs7_0729 : CodeSupport 7 [7,7,4,2,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0169 | false=>bs5_0170) (by decide +kernel) false
theorem bs7_0730 : CodeSupport 7 [7,7,4,3,3,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0405 (by decide +kernel)
theorem bs7_0731 : CodeSupport 7 [7,7,4,3,3,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0406 (by decide +kernel)
theorem bs7_0732 : CodeSupport 7 [7,7,5,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0418 (by decide +kernel)
theorem bs7_0733 : CodeSupport 7 [7,7,5,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0419 (by decide +kernel)
theorem bs7_0734 : CodeSupport 7 [7,7,5,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0420 (by decide +kernel)
theorem bs7_0735 : CodeSupport 7 [7,7,5,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0421 (by decide +kernel)
theorem bs7_0736 : CodeSupport 7 [7,7,5,5,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0428 (by decide +kernel)
theorem bs7_0737 : CodeSupport 7 [7,7,5,5,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0429 (by decide +kernel)
theorem bs7_0738 : CodeSupport 7 [7,7,5,5,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0739 : CodeSupport 7 [7,7,5,5,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0431 (by decide +kernel)
theorem bs7_0740 : CodeSupport 7 [7,7,5,5,4] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0741 : CodeSupport 7 [7,7,5,5,4] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0432 (by decide +kernel)
theorem bs7_0742 : CodeSupport 7 [7,7,6,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0433 (by decide +kernel)
theorem bs7_0743 : CodeSupport 7 [7,7,6,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0434 (by decide +kernel)
theorem bs7_0744 : CodeSupport 7 [7,7,6,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0435 (by decide +kernel)
theorem bs7_0745 : CodeSupport 7 [7,7,6,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0436 (by decide +kernel)
theorem bs7_0746 : CodeSupport 7 [7,7,6,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0437 (by decide +kernel)
theorem bs7_0747 : CodeSupport 7 [7,7,6,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0438 (by decide +kernel)
theorem bs7_0748 : CodeSupport 7 [7,7,6,3,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0439 (by decide +kernel)
theorem bs7_0749 : CodeSupport 7 [7,7,6,3,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0440 (by decide +kernel)
theorem bs7_0750 : CodeSupport 7 [7,7,6,4,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0751 : CodeSupport 7 [7,7,6,4,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0442 (by decide +kernel)
theorem bs7_0752 : CodeSupport 7 [7,7,6,5,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0753 : CodeSupport 7 [7,7,6,5,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0444 (by decide +kernel)
theorem bs7_0754 : CodeSupport 7 [7,7,7,3,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0445 (by decide +kernel)
theorem bs7_0755 : CodeSupport 7 [7,7,7,3,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0446 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
