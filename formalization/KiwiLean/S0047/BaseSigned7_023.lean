import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_005
import KiwiLean.S0047.BaseSigned6_006
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_008
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0828 : CodeSupport 7 [8,4,3,3,3,3,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0202 (by decide +kernel)
theorem bs7_0829 : CodeSupport 7 [8,4,3,3,3,3,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0203 (by decide +kernel)
theorem bs7_0830 : CodeSupport 7 [8,4,3,3,3,3,3,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0206 (by decide +kernel)
theorem bs7_0831 : CodeSupport 7 [8,4,3,3,3,3,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0207 (by decide +kernel)
theorem bs7_0832 : CodeSupport 7 [8,4,4,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0208 (by decide +kernel)
theorem bs7_0833 : CodeSupport 7 [8,4,4,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0209 (by decide +kernel)
theorem bs7_0834 : CodeSupport 7 [8,4,4,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0210 (by decide +kernel)
theorem bs7_0835 : CodeSupport 7 [8,4,4,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0211 (by decide +kernel)
theorem bs7_0836 : CodeSupport 7 [8,4,4,2,2,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0156 | false=>bs5_0157) (by decide +kernel) true
theorem bs7_0837 : CodeSupport 7 [8,4,4,2,2,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0156 | false=>bs5_0157) (by decide +kernel) false
theorem bs7_0838 : CodeSupport 7 [8,4,4,3,3,3,3] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0222 (by decide +kernel)
theorem bs7_0839 : CodeSupport 7 [8,4,4,3,3,3,3] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0223 (by decide +kernel)
theorem bs7_0840 : CodeSupport 7 [8,4,4,4,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0224 (by decide +kernel)
theorem bs7_0841 : CodeSupport 7 [8,4,4,4,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0225 (by decide +kernel)
theorem bs7_0842 : CodeSupport 7 [8,4,4,4,3,3,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0228 (by decide +kernel)
theorem bs7_0843 : CodeSupport 7 [8,4,4,4,3,3,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0229 (by decide +kernel)
theorem bs7_0844 : CodeSupport 7 [8,4,4,4,4,2,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0230 (by decide +kernel)
theorem bs7_0845 : CodeSupport 7 [8,4,4,4,4,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0231 (by decide +kernel)
theorem bs7_0846 : CodeSupport 7 [8,4,4,4,4,3,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0232 (by decide +kernel)
theorem bs7_0847 : CodeSupport 7 [8,4,4,4,4,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0233 (by decide +kernel)
theorem bs7_0848 : CodeSupport 7 [8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0264 (by decide +kernel)
theorem bs7_0849 : CodeSupport 7 [8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0155 (by decide +kernel)
theorem bs7_0850 : CodeSupport 7 [8,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0265 (by decide +kernel)
theorem bs7_0851 : CodeSupport 7 [8,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0266 (by decide +kernel)
theorem bs7_0852 : CodeSupport 7 [8,5,2,2,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0269 (by decide +kernel)
theorem bs7_0853 : CodeSupport 7 [8,5,2,2,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0270 (by decide +kernel)
theorem bs7_0854 : CodeSupport 7 [8,5,2,2,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0180 (by decide +kernel)
theorem bs7_0855 : CodeSupport 7 [8,5,2,2,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0181 (by decide +kernel)
theorem bs7_0856 : CodeSupport 7 [8,5,3,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0275 (by decide +kernel)
theorem bs7_0857 : CodeSupport 7 [8,5,3,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0276 (by decide +kernel)
theorem bs7_0858 : CodeSupport 7 [8,5,3,3,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0289 (by decide +kernel)
theorem bs7_0859 : CodeSupport 7 [8,5,3,3,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0290 (by decide +kernel)
theorem bs7_0860 : CodeSupport 7 [8,5,4,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0303 (by decide +kernel)
theorem bs7_0861 : CodeSupport 7 [8,5,4,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0304 (by decide +kernel)
theorem bs7_0862 : CodeSupport 7 [8,5,4,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0307 (by decide +kernel)
theorem bs7_0863 : CodeSupport 7 [8,5,4,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0308 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
