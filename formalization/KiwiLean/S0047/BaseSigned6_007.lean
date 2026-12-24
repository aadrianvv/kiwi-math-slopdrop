import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0252 : CodeSupport 6 [5,5,4,4,2,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0253 : CodeSupport 6 [5,5,4,4,2,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false
theorem bs6_0254 : CodeSupport 6 [5,5,4,4,3] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0255 : CodeSupport 6 [5,5,4,4,3] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false
theorem bs6_0256 : CodeSupport 6 [5,5,5,2,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0015 | false=>bs4_0016) (by decide +kernel) true
theorem bs6_0257 : CodeSupport 6 [5,5,5,2,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0015 | false=>bs4_0016) (by decide +kernel) false
theorem bs6_0258 : CodeSupport 6 [5,5,5,2,2,2] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0259 : CodeSupport 6 [5,5,5,2,2,2] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false
theorem bs6_0260 : CodeSupport 6 [5,5,5,3,2,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0261 : CodeSupport 6 [5,5,5,3,2,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false
theorem bs6_0262 : CodeSupport 6 [5,5,5,4,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) true
theorem bs6_0263 : CodeSupport 6 [5,5,5,4,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0017 | false=>bs4_0018) (by decide +kernel) false
theorem bs6_0264 : CodeSupport 6 [6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0000 (by decide +kernel)
theorem bs6_0265 : CodeSupport 6 [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0001 (by decide +kernel)
theorem bs6_0266 : CodeSupport 6 [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0002 (by decide +kernel)
theorem bs6_0267 : CodeSupport 6 [6,2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0003 (by decide +kernel)
theorem bs6_0268 : CodeSupport 6 [6,2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0004 (by decide +kernel)
theorem bs6_0269 : CodeSupport 6 [6,2,2,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0005 (by decide +kernel)
theorem bs6_0270 : CodeSupport 6 [6,2,2,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0006 (by decide +kernel)
theorem bs6_0271 : CodeSupport 6 [6,2,2,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0007 (by decide +kernel)
theorem bs6_0272 : CodeSupport 6 [6,2,2,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0008 (by decide +kernel)
theorem bs6_0273 : CodeSupport 6 [6,2,2,2,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0009 (by decide +kernel)
theorem bs6_0274 : CodeSupport 6 [6,2,2,2,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0010 (by decide +kernel)
theorem bs6_0275 : CodeSupport 6 [6,3,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0011 (by decide +kernel)
theorem bs6_0276 : CodeSupport 6 [6,3,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0012 (by decide +kernel)
theorem bs6_0277 : CodeSupport 6 [6,3,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0015 (by decide +kernel)
theorem bs6_0278 : CodeSupport 6 [6,3,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0016 (by decide +kernel)
theorem bs6_0279 : CodeSupport 6 [6,3,2,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0017 (by decide +kernel)
theorem bs6_0280 : CodeSupport 6 [6,3,2,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0018 (by decide +kernel)
theorem bs6_0281 : CodeSupport 6 [6,3,3,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0021 (by decide +kernel)
theorem bs6_0282 : CodeSupport 6 [6,3,3,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0022 (by decide +kernel)
theorem bs6_0283 : CodeSupport 6 [6,3,3,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0023 (by decide +kernel)
theorem bs6_0284 : CodeSupport 6 [6,3,3,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0024 (by decide +kernel)
theorem bs6_0285 : CodeSupport 6 [6,3,3,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0025 (by decide +kernel)
theorem bs6_0286 : CodeSupport 6 [6,3,3,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0026 (by decide +kernel)
theorem bs6_0287 : CodeSupport 6 [6,3,3,2,2,2,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true

end
end KiwiLean.S0047.BaseCert
