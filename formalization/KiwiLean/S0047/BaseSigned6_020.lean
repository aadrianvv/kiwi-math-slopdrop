import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0720 : CodeSupport 6 [11,4,3,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0200 (by decide +kernel)
theorem bs6_0721 : CodeSupport 6 [11,4,3,3] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0201 (by decide +kernel)
theorem bs6_0722 : CodeSupport 6 [11,4,4,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0202 (by decide +kernel)
theorem bs6_0723 : CodeSupport 6 [11,4,4,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0724 : CodeSupport 6 [11,4,4,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0203 (by decide +kernel)
theorem bs6_0725 : CodeSupport 6 [11,5,2,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0726 : CodeSupport 6 [11,5,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0207 (by decide +kernel)
theorem bs6_0727 : CodeSupport 6 [11,5,2,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0208 (by decide +kernel)
theorem bs6_0728 : CodeSupport 6 [11,5,3,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0209 (by decide +kernel)
theorem bs6_0729 : CodeSupport 6 [11,5,4,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0210 (by decide +kernel)
theorem bs6_0730 : CodeSupport 6 [11,5,5] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0204 (by decide +kernel)
theorem bs6_0731 : CodeSupport 6 [11,6,1,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0732 : CodeSupport 6 [11,6,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0211 (by decide +kernel)
theorem bs6_0733 : CodeSupport 6 [11,6,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0734 : CodeSupport 6 [11,6,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0212 (by decide +kernel)
theorem bs6_0735 : CodeSupport 6 [11,6,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0736 : CodeSupport 6 [11,6,3,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0214 (by decide +kernel)
theorem bs6_0737 : CodeSupport 6 [11,6,4] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0210 (by decide +kernel)
theorem bs6_0738 : CodeSupport 6 [11,7,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0739 : CodeSupport 6 [11,7,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0212 (by decide +kernel)
theorem bs6_0740 : CodeSupport 6 [11,7,3] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0214 (by decide +kernel)
theorem bs6_0741 : CodeSupport 6 [11,8,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0742 : CodeSupport 6 [11,8,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0214 (by decide +kernel)
theorem bs6_0743 : CodeSupport 6 [11,8,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0744 : CodeSupport 6 [11,8,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0214 (by decide +kernel)
theorem bs6_0745 : CodeSupport 6 [11,9,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0746 : CodeSupport 6 [11,9,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0214 (by decide +kernel)
theorem bs6_0747 : CodeSupport 6 [12,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0148 (by decide +kernel)
theorem bs6_0748 : CodeSupport 6 [12,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0149 (by decide +kernel)
theorem bs6_0749 : CodeSupport 6 [12,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0176 (by decide +kernel)
theorem bs6_0750 : CodeSupport 6 [12,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0177 (by decide +kernel)
theorem bs6_0751 : CodeSupport 6 [12,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0178 (by decide +kernel)
theorem bs6_0752 : CodeSupport 6 [12,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0179 (by decide +kernel)
theorem bs6_0753 : CodeSupport 6 [12,2,2,2,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0180 (by decide +kernel)
theorem bs6_0754 : CodeSupport 6 [12,2,2,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0181 (by decide +kernel)
theorem bs6_0755 : CodeSupport 6 [12,2,2,2,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
