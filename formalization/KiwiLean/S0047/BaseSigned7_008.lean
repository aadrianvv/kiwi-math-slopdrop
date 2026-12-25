import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0288 : CodeSupport 7 [5,4,4,3,3,3,2,1,1,1,1] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0289 : CodeSupport 7 [5,4,4,3,3,3,2,1,1,1,1] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0290 : CodeSupport 7 [5,4,4,3,3,3,2,2,2] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0291 : CodeSupport 7 [5,4,4,3,3,3,2,2,2] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0292 : CodeSupport 7 [5,4,4,4,3,2,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0293 : CodeSupport 7 [5,4,4,4,3,2,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0294 : CodeSupport 7 [5,4,4,4,3,3,2,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0085 | false=>bs5_0086) (by decide +kernel) true
theorem bs7_0295 : CodeSupport 7 [5,4,4,4,3,3,2,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0085 | false=>bs5_0086) (by decide +kernel) false
theorem bs7_0296 : CodeSupport 7 [5,4,4,4,3,3,3,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0089 | false=>bs5_0090) (by decide +kernel) true
theorem bs7_0297 : CodeSupport 7 [5,4,4,4,3,3,3,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0089 | false=>bs5_0090) (by decide +kernel) false
theorem bs7_0298 : CodeSupport 7 [5,4,4,4,4,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) true
theorem bs7_0299 : CodeSupport 7 [5,4,4,4,4,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) false
theorem bs7_0300 : CodeSupport 7 [5,4,4,4,4,3,2,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0087 | false=>bs5_0088) (by decide +kernel) true
theorem bs7_0301 : CodeSupport 7 [5,4,4,4,4,3,2,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0087 | false=>bs5_0088) (by decide +kernel) false
theorem bs7_0302 : CodeSupport 7 [5,4,4,4,4,3,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0089 | false=>bs5_0090) (by decide +kernel) true
theorem bs7_0303 : CodeSupport 7 [5,4,4,4,4,3,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0089 | false=>bs5_0090) (by decide +kernel) false
theorem bs7_0304 : CodeSupport 7 [5,4,4,4,4,3,3,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0089 | false=>bs5_0090) (by decide +kernel) true
theorem bs7_0305 : CodeSupport 7 [5,4,4,4,4,3,3,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0089 | false=>bs5_0090) (by decide +kernel) false
theorem bs7_0306 : CodeSupport 7 [5,4,4,4,4,4,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0087 | false=>bs5_0088) (by decide +kernel) true
theorem bs7_0307 : CodeSupport 7 [5,4,4,4,4,4,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0087 | false=>bs5_0088) (by decide +kernel) false
theorem bs7_0308 : CodeSupport 7 [5,4,4,4,4,4,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0089 | false=>bs5_0090) (by decide +kernel) true
theorem bs7_0309 : CodeSupport 7 [5,4,4,4,4,4,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0089 | false=>bs5_0090) (by decide +kernel) false
theorem bs7_0310 : CodeSupport 7 [5,4,4,4,4,4,3] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0089 | false=>bs5_0090) (by decide +kernel) true
theorem bs7_0311 : CodeSupport 7 [5,4,4,4,4,4,3] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0089 | false=>bs5_0090) (by decide +kernel) false
theorem bs7_0312 : CodeSupport 7 [5,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0313 : CodeSupport 7 [5,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0314 : CodeSupport 7 [5,5,2,2,2,2,2,2,2,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0315 : CodeSupport 7 [5,5,2,2,2,2,2,2,2,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0316 : CodeSupport 7 [5,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0317 : CodeSupport 7 [5,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0318 : CodeSupport 7 [5,5,4,3,3,2,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) true
theorem bs7_0319 : CodeSupport 7 [5,5,4,3,3,2,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) false
theorem bs7_0320 : CodeSupport 7 [5,5,4,3,3,3,2,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0093 | false=>bs5_0094) (by decide +kernel) true
theorem bs7_0321 : CodeSupport 7 [5,5,4,3,3,3,2,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0093 | false=>bs5_0094) (by decide +kernel) false
theorem bs7_0322 : CodeSupport 7 [5,5,4,4,2,2,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) true
theorem bs7_0323 : CodeSupport 7 [5,5,4,4,2,2,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
