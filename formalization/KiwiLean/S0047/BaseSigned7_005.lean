import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0180 : CodeSupport 7 [4,3,3,3,3,3,3,2,2,2] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0181 : CodeSupport 7 [4,3,3,3,3,3,3,2,2,2] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0182 : CodeSupport 7 [4,3,3,3,3,3,3,3,1,1,1] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0183 : CodeSupport 7 [4,3,3,3,3,3,3,3,1,1,1] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0184 : CodeSupport 7 [4,4,2,2,2,2,2,2,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0185 : CodeSupport 7 [4,4,2,2,2,2,2,2,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0186 : CodeSupport 7 [4,4,2,2,2,2,2,2,2,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0187 : CodeSupport 7 [4,4,2,2,2,2,2,2,2,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0188 : CodeSupport 7 [4,4,3,3,3,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0189 : CodeSupport 7 [4,4,3,3,3,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0190 : CodeSupport 7 [4,4,3,3,3,3,2,2,2,1,1] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0191 : CodeSupport 7 [4,4,3,3,3,3,2,2,2,1,1] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0192 : CodeSupport 7 [4,4,4,2,2,2,2,2,2,2,2] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0193 : CodeSupport 7 [4,4,4,2,2,2,2,2,2,2,2] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0194 : CodeSupport 7 [4,4,4,3,3,2,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0195 : CodeSupport 7 [4,4,4,3,3,2,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0196 : CodeSupport 7 [4,4,4,3,3,2,2,2,1,1,1,1] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0197 : CodeSupport 7 [4,4,4,3,3,2,2,2,1,1,1,1] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0198 : CodeSupport 7 [4,4,4,3,3,3,3,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0047 | false=>bs5_0048) (by decide +kernel) true
theorem bs7_0199 : CodeSupport 7 [4,4,4,3,3,3,3,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0047 | false=>bs5_0048) (by decide +kernel) false
theorem bs7_0200 : CodeSupport 7 [4,4,4,4,3,3,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0037 | false=>bs5_0038) (by decide +kernel) true
theorem bs7_0201 : CodeSupport 7 [4,4,4,4,3,3,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0037 | false=>bs5_0038) (by decide +kernel) false
theorem bs7_0202 : CodeSupport 7 [4,4,4,4,3,3,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0051 | false=>bs5_0052) (by decide +kernel) true
theorem bs7_0203 : CodeSupport 7 [4,4,4,4,3,3,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0051 | false=>bs5_0052) (by decide +kernel) false
theorem bs7_0204 : CodeSupport 7 [4,4,4,4,4,3,3,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0055 | false=>bs5_0056) (by decide +kernel) true
theorem bs7_0205 : CodeSupport 7 [4,4,4,4,4,3,3,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0055 | false=>bs5_0056) (by decide +kernel) false
theorem bs7_0206 : CodeSupport 7 [4,4,4,4,4,4,4] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0055 | false=>bs5_0056) (by decide +kernel) true
theorem bs7_0207 : CodeSupport 7 [4,4,4,4,4,4,4] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0055 | false=>bs5_0056) (by decide +kernel) false
theorem bs7_0208 : CodeSupport 7 [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0209 : CodeSupport 7 [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0210 : CodeSupport 7 [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0211 : CodeSupport 7 [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0212 : CodeSupport 7 [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0213 : CodeSupport 7 [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0214 : CodeSupport 7 [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0215 : CodeSupport 7 [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
