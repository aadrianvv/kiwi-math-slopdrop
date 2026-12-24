import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0072 : CodeSupport 6 [3,3,3,3,3,2,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0073 : CodeSupport 6 [3,3,3,3,3,2,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0074 : CodeSupport 6 [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0075 : CodeSupport 6 [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0076 : CodeSupport 6 [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0077 : CodeSupport 6 [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0078 : CodeSupport 6 [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0079 : CodeSupport 6 [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0080 : CodeSupport 6 [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0081 : CodeSupport 6 [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0082 : CodeSupport 6 [4,2,2,2,2,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0083 : CodeSupport 6 [4,2,2,2,2,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0084 : CodeSupport 6 [4,2,2,2,2,2,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0085 : CodeSupport 6 [4,2,2,2,2,2,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0086 : CodeSupport 6 [4,2,2,2,2,2,2,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0087 : CodeSupport 6 [4,2,2,2,2,2,2,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0088 : CodeSupport 6 [4,2,2,2,2,2,2,2,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0089 : CodeSupport 6 [4,2,2,2,2,2,2,2,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0090 : CodeSupport 6 [4,2,2,2,2,2,2,2,2,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0091 : CodeSupport 6 [4,2,2,2,2,2,2,2,2,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0092 : CodeSupport 6 [4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0093 : CodeSupport 6 [4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0094 : CodeSupport 6 [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0095 : CodeSupport 6 [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0096 : CodeSupport 6 [4,3,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0097 : CodeSupport 6 [4,3,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0098 : CodeSupport 6 [4,3,2,2,2,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0099 : CodeSupport 6 [4,3,2,2,2,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0100 : CodeSupport 6 [4,3,2,2,2,2,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0101 : CodeSupport 6 [4,3,2,2,2,2,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0102 : CodeSupport 6 [4,3,2,2,2,2,2,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0103 : CodeSupport 6 [4,3,2,2,2,2,2,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0104 : CodeSupport 6 [4,3,2,2,2,2,2,2,2] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0105 : CodeSupport 6 [4,3,2,2,2,2,2,2,2] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0106 : CodeSupport 6 [4,3,3,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0107 : CodeSupport 6 [4,3,3,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
