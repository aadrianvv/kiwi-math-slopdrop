import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_003
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_005
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0792 : CodeSupport 7 [8,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0092 (by decide +kernel)
theorem bs7_0793 : CodeSupport 7 [8,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0093 (by decide +kernel)
theorem bs7_0794 : CodeSupport 7 [8,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0094 (by decide +kernel)
theorem bs7_0795 : CodeSupport 7 [8,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0095 (by decide +kernel)
theorem bs7_0796 : CodeSupport 7 [8,3,3,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0096 (by decide +kernel)
theorem bs7_0797 : CodeSupport 7 [8,3,3,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0097 (by decide +kernel)
theorem bs7_0798 : CodeSupport 7 [8,3,3,3,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0106 (by decide +kernel)
theorem bs7_0799 : CodeSupport 7 [8,3,3,3,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0107 (by decide +kernel)
theorem bs7_0800 : CodeSupport 7 [8,3,3,3,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0108 (by decide +kernel)
theorem bs7_0801 : CodeSupport 7 [8,3,3,3,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0109 (by decide +kernel)
theorem bs7_0802 : CodeSupport 7 [8,3,3,3,3,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0118 (by decide +kernel)
theorem bs7_0803 : CodeSupport 7 [8,3,3,3,3,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0119 (by decide +kernel)
theorem bs7_0804 : CodeSupport 7 [8,3,3,3,3,3,3,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0164 | false=>bs5_0165) (by decide +kernel) true
theorem bs7_0805 : CodeSupport 7 [8,3,3,3,3,3,3,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0164 | false=>bs5_0165) (by decide +kernel) false
theorem bs7_0806 : CodeSupport 7 [8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0152 (by decide +kernel)
theorem bs7_0807 : CodeSupport 7 [8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0153 (by decide +kernel)
theorem bs7_0808 : CodeSupport 7 [8,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0154 (by decide +kernel)
theorem bs7_0809 : CodeSupport 7 [8,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0155 (by decide +kernel)
theorem bs7_0810 : CodeSupport 7 [8,4,2,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0158 (by decide +kernel)
theorem bs7_0811 : CodeSupport 7 [8,4,2,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0159 (by decide +kernel)
theorem bs7_0812 : CodeSupport 7 [8,4,2,2,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0160 (by decide +kernel)
theorem bs7_0813 : CodeSupport 7 [8,4,2,2,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0161 (by decide +kernel)
theorem bs7_0814 : CodeSupport 7 [8,4,2,2,2,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0164 (by decide +kernel)
theorem bs7_0815 : CodeSupport 7 [8,4,2,2,2,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0165 (by decide +kernel)
theorem bs7_0816 : CodeSupport 7 [8,4,2,2,2,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0166 (by decide +kernel)
theorem bs7_0817 : CodeSupport 7 [8,4,2,2,2,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0167 (by decide +kernel)
theorem bs7_0818 : CodeSupport 7 [8,4,2,2,2,2,2,2,2,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0168 (by decide +kernel)
theorem bs7_0819 : CodeSupport 7 [8,4,2,2,2,2,2,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0169 (by decide +kernel)
theorem bs7_0820 : CodeSupport 7 [8,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0170 (by decide +kernel)
theorem bs7_0821 : CodeSupport 7 [8,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0171 (by decide +kernel)
theorem bs7_0822 : CodeSupport 7 [8,4,3,2,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0174 (by decide +kernel)
theorem bs7_0823 : CodeSupport 7 [8,4,3,2,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0175 (by decide +kernel)
theorem bs7_0824 : CodeSupport 7 [8,4,3,3,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0184 (by decide +kernel)
theorem bs7_0825 : CodeSupport 7 [8,4,3,3,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0185 (by decide +kernel)
theorem bs7_0826 : CodeSupport 7 [8,4,3,3,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0186 (by decide +kernel)
theorem bs7_0827 : CodeSupport 7 [8,4,3,3,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0187 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
