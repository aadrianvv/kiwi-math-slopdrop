import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.BaseSigned5_006
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0792 : CodeSupport 6 [13,2,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0196 (by decide +kernel)
theorem bs6_0793 : CodeSupport 6 [13,2,2,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0794 : CodeSupport 6 [13,2,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0197 (by decide +kernel)
theorem bs6_0795 : CodeSupport 6 [13,2,2,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0796 : CodeSupport 6 [13,2,2,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0199 (by decide +kernel)
theorem bs6_0797 : CodeSupport 6 [13,3,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0205 (by decide +kernel)
theorem bs6_0798 : CodeSupport 6 [13,3,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0206 (by decide +kernel)
theorem bs6_0799 : CodeSupport 6 [13,3,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0207 (by decide +kernel)
theorem bs6_0800 : CodeSupport 6 [13,3,3,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0209 (by decide +kernel)
theorem bs6_0801 : CodeSupport 6 [13,4,1,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0802 : CodeSupport 6 [13,4,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0211 (by decide +kernel)
theorem bs6_0803 : CodeSupport 6 [13,4,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0212 (by decide +kernel)
theorem bs6_0804 : CodeSupport 6 [13,4,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0805 : CodeSupport 6 [13,4,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0213 (by decide +kernel)
theorem bs6_0806 : CodeSupport 6 [13,4,3,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0214 (by decide +kernel)
theorem bs6_0807 : CodeSupport 6 [13,5,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0808 : CodeSupport 6 [13,5,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0215 (by decide +kernel)
theorem bs6_0809 : CodeSupport 6 [13,5,3] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0810 : CodeSupport 6 [13,5,3] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0214 (by decide +kernel)
theorem bs6_0811 : CodeSupport 6 [13,6,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0217 (by decide +kernel)
theorem bs6_0812 : CodeSupport 6 [13,7,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0813 : CodeSupport 6 [13,7,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0217 (by decide +kernel)
theorem bs6_0814 : CodeSupport 6 [14,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0193 (by decide +kernel)
theorem bs6_0815 : CodeSupport 6 [14,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0194 (by decide +kernel)
theorem bs6_0816 : CodeSupport 6 [14,2,2,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0817 : CodeSupport 6 [14,2,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0207 (by decide +kernel)
theorem bs6_0818 : CodeSupport 6 [14,2,2,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0819 : CodeSupport 6 [14,2,2,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0208 (by decide +kernel)
theorem bs6_0820 : CodeSupport 6 [14,3,1,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0821 : CodeSupport 6 [14,3,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0211 (by decide +kernel)
theorem bs6_0822 : CodeSupport 6 [14,3,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0212 (by decide +kernel)
theorem bs6_0823 : CodeSupport 6 [14,3,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0824 : CodeSupport 6 [14,3,3,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0214 (by decide +kernel)
theorem bs6_0825 : CodeSupport 6 [14,4,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0215 (by decide +kernel)
theorem bs6_0826 : CodeSupport 6 [14,4,3] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0214 (by decide +kernel)
theorem bs6_0827 : CodeSupport 6 [14,5,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
