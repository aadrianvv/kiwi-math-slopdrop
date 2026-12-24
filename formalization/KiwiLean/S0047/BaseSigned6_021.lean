import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.BaseSigned5_006
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0756 : CodeSupport 6 [12,2,2,2,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0183 (by decide +kernel)
theorem bs6_0757 : CodeSupport 6 [12,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0193 (by decide +kernel)
theorem bs6_0758 : CodeSupport 6 [12,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0194 (by decide +kernel)
theorem bs6_0759 : CodeSupport 6 [12,3,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0195 (by decide +kernel)
theorem bs6_0760 : CodeSupport 6 [12,3,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0196 (by decide +kernel)
theorem bs6_0761 : CodeSupport 6 [12,3,2,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0762 : CodeSupport 6 [12,3,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0197 (by decide +kernel)
theorem bs6_0763 : CodeSupport 6 [12,3,2,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0199 (by decide +kernel)
theorem bs6_0764 : CodeSupport 6 [12,3,3,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0200 (by decide +kernel)
theorem bs6_0765 : CodeSupport 6 [12,3,3,3] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0201 (by decide +kernel)
theorem bs6_0766 : CodeSupport 6 [12,4,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0205 (by decide +kernel)
theorem bs6_0767 : CodeSupport 6 [12,4,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0206 (by decide +kernel)
theorem bs6_0768 : CodeSupport 6 [12,4,2,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0769 : CodeSupport 6 [12,4,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0207 (by decide +kernel)
theorem bs6_0770 : CodeSupport 6 [12,4,3,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0209 (by decide +kernel)
theorem bs6_0771 : CodeSupport 6 [12,4,4,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0772 : CodeSupport 6 [12,4,4,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0210 (by decide +kernel)
theorem bs6_0773 : CodeSupport 6 [12,5,1,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0774 : CodeSupport 6 [12,5,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0211 (by decide +kernel)
theorem bs6_0775 : CodeSupport 6 [12,5,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0212 (by decide +kernel)
theorem bs6_0776 : CodeSupport 6 [12,5,4] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0210 (by decide +kernel)
theorem bs6_0777 : CodeSupport 6 [12,6,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0778 : CodeSupport 6 [12,6,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0215 (by decide +kernel)
theorem bs6_0779 : CodeSupport 6 [12,6,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0216 (by decide +kernel)
theorem bs6_0780 : CodeSupport 6 [12,6,3] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0781 : CodeSupport 6 [12,6,3] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0214 (by decide +kernel)
theorem bs6_0782 : CodeSupport 6 [12,7,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0216 (by decide +kernel)
theorem bs6_0783 : CodeSupport 6 [12,7,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0784 : CodeSupport 6 [12,7,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0216 (by decide +kernel)
theorem bs6_0785 : CodeSupport 6 [12,8,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0786 : CodeSupport 6 [12,8,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0216 (by decide +kernel)
theorem bs6_0787 : CodeSupport 6 [13,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0176 (by decide +kernel)
theorem bs6_0788 : CodeSupport 6 [13,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0177 (by decide +kernel)
theorem bs6_0789 : CodeSupport 6 [13,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0193 (by decide +kernel)
theorem bs6_0790 : CodeSupport 6 [13,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0194 (by decide +kernel)
theorem bs6_0791 : CodeSupport 6 [13,2,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0195 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
