import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0216 : CodeSupport 6 [5,4,3,3,1,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0217 : CodeSupport 6 [5,4,3,3,1,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0218 : CodeSupport 6 [5,4,3,3,2,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0219 : CodeSupport 6 [5,4,3,3,2,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0220 : CodeSupport 6 [5,4,3,3,2,2,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0015 | false=>bs4_0016) (by decide +kernel) true
theorem bs6_0221 : CodeSupport 6 [5,4,3,3,2,2,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0015 | false=>bs4_0016) (by decide +kernel) false
theorem bs6_0222 : CodeSupport 6 [5,4,3,3,3,3] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0223 : CodeSupport 6 [5,4,3,3,3,3] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false
theorem bs6_0224 : CodeSupport 6 [5,4,4,1,1,1,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0225 : CodeSupport 6 [5,4,4,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0226 : CodeSupport 6 [5,4,4,3,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0227 : CodeSupport 6 [5,4,4,3,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0228 : CodeSupport 6 [5,4,4,3,3,2] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0229 : CodeSupport 6 [5,4,4,3,3,2] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false
theorem bs6_0230 : CodeSupport 6 [5,4,4,4,2,2] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0231 : CodeSupport 6 [5,4,4,4,2,2] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false
theorem bs6_0232 : CodeSupport 6 [5,4,4,4,3,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0233 : CodeSupport 6 [5,4,4,4,3,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false
theorem bs6_0234 : CodeSupport 6 [5,5,2,2,2,2,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0235 : CodeSupport 6 [5,5,2,2,2,2,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0236 : CodeSupport 6 [5,5,3,1,1,1,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0237 : CodeSupport 6 [5,5,3,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0238 : CodeSupport 6 [5,5,3,2,1,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0239 : CodeSupport 6 [5,5,3,2,1,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0240 : CodeSupport 6 [5,5,3,3,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0241 : CodeSupport 6 [5,5,3,3,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0242 : CodeSupport 6 [5,5,4,1,1,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0243 : CodeSupport 6 [5,5,4,1,1,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0244 : CodeSupport 6 [5,5,4,2,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0245 : CodeSupport 6 [5,5,4,2,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0246 : CodeSupport 6 [5,5,4,3,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0015 | false=>bs4_0016) (by decide +kernel) true
theorem bs6_0247 : CodeSupport 6 [5,5,4,3,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0015 | false=>bs4_0016) (by decide +kernel) false
theorem bs6_0248 : CodeSupport 6 [5,5,4,3,2,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0249 : CodeSupport 6 [5,5,4,3,2,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false
theorem bs6_0250 : CodeSupport 6 [5,5,4,3,2,2] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0251 : CodeSupport 6 [5,5,4,3,2,2] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
