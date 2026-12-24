import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0684 : CodeSupport 6 [10,7,3,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0210 (by decide +kernel)
theorem bs6_0685 : CodeSupport 6 [10,8,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0686 : CodeSupport 6 [10,8,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0209 (by decide +kernel)
theorem bs6_0687 : CodeSupport 6 [10,8,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0688 : CodeSupport 6 [10,8,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0210 (by decide +kernel)
theorem bs6_0689 : CodeSupport 6 [10,9,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0210 (by decide +kernel)
theorem bs6_0690 : CodeSupport 6 [10,10,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0210 (by decide +kernel)
theorem bs6_0691 : CodeSupport 6 [11,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0103 (by decide +kernel)
theorem bs6_0692 : CodeSupport 6 [11,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0104 (by decide +kernel)
theorem bs6_0693 : CodeSupport 6 [11,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0148 (by decide +kernel)
theorem bs6_0694 : CodeSupport 6 [11,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0149 (by decide +kernel)
theorem bs6_0695 : CodeSupport 6 [11,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0150 (by decide +kernel)
theorem bs6_0696 : CodeSupport 6 [11,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0151 (by decide +kernel)
theorem bs6_0697 : CodeSupport 6 [11,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0152 (by decide +kernel)
theorem bs6_0698 : CodeSupport 6 [11,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0153 (by decide +kernel)
theorem bs6_0699 : CodeSupport 6 [11,2,2,2,2,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0154 (by decide +kernel)
theorem bs6_0700 : CodeSupport 6 [11,2,2,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0155 (by decide +kernel)
theorem bs6_0701 : CodeSupport 6 [11,2,2,2,2,2] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0156 (by decide +kernel)
theorem bs6_0702 : CodeSupport 6 [11,2,2,2,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0157 (by decide +kernel)
theorem bs6_0703 : CodeSupport 6 [11,3,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0176 (by decide +kernel)
theorem bs6_0704 : CodeSupport 6 [11,3,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0177 (by decide +kernel)
theorem bs6_0705 : CodeSupport 6 [11,3,2,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0178 (by decide +kernel)
theorem bs6_0706 : CodeSupport 6 [11,3,2,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0179 (by decide +kernel)
theorem bs6_0707 : CodeSupport 6 [11,3,2,2,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0180 (by decide +kernel)
theorem bs6_0708 : CodeSupport 6 [11,3,2,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0181 (by decide +kernel)
theorem bs6_0709 : CodeSupport 6 [11,3,2,2,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0710 : CodeSupport 6 [11,3,2,2,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0183 (by decide +kernel)
theorem bs6_0711 : CodeSupport 6 [11,3,3,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0184 (by decide +kernel)
theorem bs6_0712 : CodeSupport 6 [11,3,3,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0185 (by decide +kernel)
theorem bs6_0713 : CodeSupport 6 [11,3,3,3,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0189 (by decide +kernel)
theorem bs6_0714 : CodeSupport 6 [11,4,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0193 (by decide +kernel)
theorem bs6_0715 : CodeSupport 6 [11,4,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0194 (by decide +kernel)
theorem bs6_0716 : CodeSupport 6 [11,4,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0195 (by decide +kernel)
theorem bs6_0717 : CodeSupport 6 [11,4,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0196 (by decide +kernel)
theorem bs6_0718 : CodeSupport 6 [11,4,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0197 (by decide +kernel)
theorem bs6_0719 : CodeSupport 6 [11,4,2,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0199 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
