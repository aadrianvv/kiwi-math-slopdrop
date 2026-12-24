import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0144 : CodeSupport 6 [4,4,4,4,2,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) true
theorem bs6_0145 : CodeSupport 6 [4,4,4,4,2,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) false
theorem bs6_0146 : CodeSupport 6 [4,4,4,4,3,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) true
theorem bs6_0147 : CodeSupport 6 [4,4,4,4,3,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) false
theorem bs6_0148 : CodeSupport 6 [4,4,4,4,3,2] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) true
theorem bs6_0149 : CodeSupport 6 [4,4,4,4,3,2] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) false
theorem bs6_0150 : CodeSupport 6 [4,4,4,4,4,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) true
theorem bs6_0151 : CodeSupport 6 [4,4,4,4,4,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0011 | false=>bs4_0012) (by decide +kernel) false
theorem bs6_0152 : CodeSupport 6 [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0153 : CodeSupport 6 [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0154 : CodeSupport 6 [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0155 : CodeSupport 6 [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0156 : CodeSupport 6 [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0157 : CodeSupport 6 [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0158 : CodeSupport 6 [5,2,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0159 : CodeSupport 6 [5,2,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0160 : CodeSupport 6 [5,2,2,2,2,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0161 : CodeSupport 6 [5,2,2,2,2,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0162 : CodeSupport 6 [5,2,2,2,2,2,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0163 : CodeSupport 6 [5,2,2,2,2,2,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0164 : CodeSupport 6 [5,2,2,2,2,2,2,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0165 : CodeSupport 6 [5,2,2,2,2,2,2,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0166 : CodeSupport 6 [5,2,2,2,2,2,2,2,1,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0167 : CodeSupport 6 [5,2,2,2,2,2,2,2,1,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0168 : CodeSupport 6 [5,2,2,2,2,2,2,2,2] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0169 : CodeSupport 6 [5,2,2,2,2,2,2,2,2] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0170 : CodeSupport 6 [5,3,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0171 : CodeSupport 6 [5,3,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0172 : CodeSupport 6 [5,3,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0173 : CodeSupport 6 [5,3,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0174 : CodeSupport 6 [5,3,2,2,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0175 : CodeSupport 6 [5,3,2,2,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0176 : CodeSupport 6 [5,3,2,2,2,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0177 : CodeSupport 6 [5,3,2,2,2,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0178 : CodeSupport 6 [5,3,2,2,2,2,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0179 : CodeSupport 6 [5,3,2,2,2,2,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
