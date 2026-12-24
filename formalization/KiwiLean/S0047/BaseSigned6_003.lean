import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0108 : CodeSupport 6 [4,3,3,2,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0109 : CodeSupport 6 [4,3,3,2,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0110 : CodeSupport 6 [4,3,3,2,2,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0111 : CodeSupport 6 [4,3,3,2,2,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0112 : CodeSupport 6 [4,3,3,2,2,2,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0113 : CodeSupport 6 [4,3,3,2,2,2,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0114 : CodeSupport 6 [4,3,3,2,2,2,2,2,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0115 : CodeSupport 6 [4,3,3,2,2,2,2,2,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0116 : CodeSupport 6 [4,3,3,3,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0117 : CodeSupport 6 [4,3,3,3,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0118 : CodeSupport 6 [4,3,3,3,2,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0119 : CodeSupport 6 [4,3,3,3,2,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0120 : CodeSupport 6 [4,3,3,3,2,2,2,1,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0121 : CodeSupport 6 [4,3,3,3,2,2,2,1,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0122 : CodeSupport 6 [4,3,3,3,2,2,2,2] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0123 : CodeSupport 6 [4,3,3,3,2,2,2,2] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0124 : CodeSupport 6 [4,3,3,3,3,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0125 : CodeSupport 6 [4,3,3,3,3,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0126 : CodeSupport 6 [4,3,3,3,3,2,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0127 : CodeSupport 6 [4,3,3,3,3,2,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0128 : CodeSupport 6 [4,4,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0129 : CodeSupport 6 [4,4,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0130 : CodeSupport 6 [4,4,3,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0131 : CodeSupport 6 [4,4,3,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0132 : CodeSupport 6 [4,4,3,2,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0133 : CodeSupport 6 [4,4,3,2,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0134 : CodeSupport 6 [4,4,3,3,2,2,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0135 : CodeSupport 6 [4,4,3,3,2,2,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0136 : CodeSupport 6 [4,4,4,3,1,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0137 : CodeSupport 6 [4,4,4,3,1,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0138 : CodeSupport 6 [4,4,4,3,2,2,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) true
theorem bs6_0139 : CodeSupport 6 [4,4,4,3,2,2,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) false
theorem bs6_0140 : CodeSupport 6 [4,4,4,3,3,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) true
theorem bs6_0141 : CodeSupport 6 [4,4,4,3,3,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) false
theorem bs6_0142 : CodeSupport 6 [4,4,4,3,3,3] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) true
theorem bs6_0143 : CodeSupport 6 [4,4,4,3,3,3] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
