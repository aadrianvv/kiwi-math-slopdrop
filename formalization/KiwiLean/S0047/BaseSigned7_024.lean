import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.BaseSigned6_008
import KiwiLean.S0047.BaseSigned6_009
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.BaseSigned6_011
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0864 : CodeSupport 7 [8,5,4,2,2,2,2,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0182 | false=>bs5_0183) (by decide +kernel) true
theorem bs7_0865 : CodeSupport 7 [8,5,4,2,2,2,2,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0182 | false=>bs5_0183) (by decide +kernel) false
theorem bs7_0866 : CodeSupport 7 [8,5,4,4,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0317 (by decide +kernel)
theorem bs7_0867 : CodeSupport 7 [8,5,4,4,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0318 (by decide +kernel)
theorem bs7_0868 : CodeSupport 7 [8,5,4,4,3,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0321 (by decide +kernel)
theorem bs7_0869 : CodeSupport 7 [8,5,4,4,3,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0322 (by decide +kernel)
theorem bs7_0870 : CodeSupport 7 [8,5,5,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0327 (by decide +kernel)
theorem bs7_0871 : CodeSupport 7 [8,5,5,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0328 (by decide +kernel)
theorem bs7_0872 : CodeSupport 7 [8,5,5,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0329 (by decide +kernel)
theorem bs7_0873 : CodeSupport 7 [8,5,5,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0330 (by decide +kernel)
theorem bs7_0874 : CodeSupport 7 [8,5,5,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0331 (by decide +kernel)
theorem bs7_0875 : CodeSupport 7 [8,5,5,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0332 (by decide +kernel)
theorem bs7_0876 : CodeSupport 7 [8,5,5,4,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0337 (by decide +kernel)
theorem bs7_0877 : CodeSupport 7 [8,5,5,4,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0338 (by decide +kernel)
theorem bs7_0878 : CodeSupport 7 [8,5,5,4,2,2,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0339 (by decide +kernel)
theorem bs7_0879 : CodeSupport 7 [8,5,5,4,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0340 (by decide +kernel)
theorem bs7_0880 : CodeSupport 7 [8,5,5,4,3,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0881 : CodeSupport 7 [8,5,5,4,3,2,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0342 (by decide +kernel)
theorem bs7_0882 : CodeSupport 7 [8,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0357 (by decide +kernel)
theorem bs7_0883 : CodeSupport 7 [8,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0358 (by decide +kernel)
theorem bs7_0884 : CodeSupport 7 [8,6,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0361 (by decide +kernel)
theorem bs7_0885 : CodeSupport 7 [8,6,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0362 (by decide +kernel)
theorem bs7_0886 : CodeSupport 7 [8,6,2,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0363 (by decide +kernel)
theorem bs7_0887 : CodeSupport 7 [8,6,2,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0364 (by decide +kernel)
theorem bs7_0888 : CodeSupport 7 [8,6,2,2,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0367 (by decide +kernel)
theorem bs7_0889 : CodeSupport 7 [8,6,2,2,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0368 (by decide +kernel)
theorem bs7_0890 : CodeSupport 7 [8,6,2,2,2,2,2,2,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0154 | false=>bs5_0155) (by decide +kernel) true
theorem bs7_0891 : CodeSupport 7 [8,6,2,2,2,2,2,2,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0154 | false=>bs5_0155) (by decide +kernel) false
theorem bs7_0892 : CodeSupport 7 [8,6,4,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0391 (by decide +kernel)
theorem bs7_0893 : CodeSupport 7 [8,6,4,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0392 (by decide +kernel)
theorem bs7_0894 : CodeSupport 7 [8,6,4,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0393 (by decide +kernel)
theorem bs7_0895 : CodeSupport 7 [8,6,4,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0394 (by decide +kernel)
theorem bs7_0896 : CodeSupport 7 [8,6,5,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0420 (by decide +kernel)
theorem bs7_0897 : CodeSupport 7 [8,6,5,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0421 (by decide +kernel)
theorem bs7_0898 : CodeSupport 7 [8,6,5,5,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0899 : CodeSupport 7 [8,6,5,5,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0431 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
