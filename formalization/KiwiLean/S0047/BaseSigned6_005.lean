import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0180 : CodeSupport 6 [5,3,2,2,2,2,2,1,1,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0181 : CodeSupport 6 [5,3,2,2,2,2,2,1,1,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0182 : CodeSupport 6 [5,3,2,2,2,2,2,2,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0183 : CodeSupport 6 [5,3,2,2,2,2,2,2,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0184 : CodeSupport 6 [5,3,3,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0185 : CodeSupport 6 [5,3,3,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0186 : CodeSupport 6 [5,3,3,2,2,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0187 : CodeSupport 6 [5,3,3,2,2,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0188 : CodeSupport 6 [5,3,3,2,2,2,1,1,1,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0189 : CodeSupport 6 [5,3,3,2,2,2,1,1,1,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0190 : CodeSupport 6 [5,3,3,2,2,2,2,1,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0191 : CodeSupport 6 [5,3,3,2,2,2,2,1,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0192 : CodeSupport 6 [5,3,3,2,2,2,2,2] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0193 : CodeSupport 6 [5,3,3,2,2,2,2,2] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0194 : CodeSupport 6 [5,3,3,3,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0195 : CodeSupport 6 [5,3,3,3,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0196 : CodeSupport 6 [5,3,3,3,2,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0197 : CodeSupport 6 [5,3,3,3,2,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0198 : CodeSupport 6 [5,3,3,3,2,2,1,1,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0199 : CodeSupport 6 [5,3,3,3,2,2,1,1,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0200 : CodeSupport 6 [5,3,3,3,2,2,2,1] true :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs6_0201 : CodeSupport 6 [5,3,3,3,2,2,2,1] false :=
  kernelCode (m:=6) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs6_0202 : CodeSupport 6 [5,3,3,3,3,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0203 : CodeSupport 6 [5,3,3,3,3,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0204 : CodeSupport 6 [5,3,3,3,3,2,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0015 | false=>bs4_0016) (by decide +kernel) true
theorem bs6_0205 : CodeSupport 6 [5,3,3,3,3,2,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0015 | false=>bs4_0016) (by decide +kernel) false
theorem bs6_0206 : CodeSupport 6 [5,3,3,3,3,3,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0015 | false=>bs4_0016) (by decide +kernel) true
theorem bs6_0207 : CodeSupport 6 [5,3,3,3,3,3,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0015 | false=>bs4_0016) (by decide +kernel) false
theorem bs6_0208 : CodeSupport 6 [5,4,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0209 : CodeSupport 6 [5,4,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0210 : CodeSupport 6 [5,4,2,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0211 : CodeSupport 6 [5,4,2,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0212 : CodeSupport 6 [5,4,2,2,2,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0213 : CodeSupport 6 [5,4,2,2,2,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs6_0214 : CodeSupport 6 [5,4,3,2,1,1,1,1,1,1,1] true :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs6_0215 : CodeSupport 6 [5,4,3,2,1,1,1,1,1,1,1] false :=
  kernelCode (m:=6) (j:=2) (by decide +kernel) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
