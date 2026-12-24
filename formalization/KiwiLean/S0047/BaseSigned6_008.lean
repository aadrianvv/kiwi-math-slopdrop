import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0288 : CodeSupport 6 [6,3,3,2,2,2,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0289 : CodeSupport 6 [6,3,3,3,1,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0290 : CodeSupport 6 [6,3,3,3,1,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0291 : CodeSupport 6 [6,3,3,3,2,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0292 : CodeSupport 6 [6,3,3,3,2,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0293 : CodeSupport 6 [6,3,3,3,2,2,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0020 | false=>bs4_0021) (by decide +kernel) true
theorem bs6_0294 : CodeSupport 6 [6,3,3,3,2,2,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0020 | false=>bs4_0021) (by decide +kernel) false
theorem bs6_0295 : CodeSupport 6 [6,3,3,3,3,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0020 | false=>bs4_0021) (by decide +kernel) true
theorem bs6_0296 : CodeSupport 6 [6,3,3,3,3,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0020 | false=>bs4_0021) (by decide +kernel) false
theorem bs6_0297 : CodeSupport 6 [6,3,3,3,3,2,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0022 | false=>bs4_0023) (by decide +kernel) true
theorem bs6_0298 : CodeSupport 6 [6,3,3,3,3,2,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0022 | false=>bs4_0023) (by decide +kernel) false
theorem bs6_0299 : CodeSupport 6 [6,3,3,3,3,3] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0022 | false=>bs4_0023) (by decide +kernel) true
theorem bs6_0300 : CodeSupport 6 [6,3,3,3,3,3] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0022 | false=>bs4_0023) (by decide +kernel) false
theorem bs6_0301 : CodeSupport 6 [6,4,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0027 (by decide +kernel)
theorem bs6_0302 : CodeSupport 6 [6,4,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0028 (by decide +kernel)
theorem bs6_0303 : CodeSupport 6 [6,4,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0029 (by decide +kernel)
theorem bs6_0304 : CodeSupport 6 [6,4,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0030 (by decide +kernel)
theorem bs6_0305 : CodeSupport 6 [6,4,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0031 (by decide +kernel)
theorem bs6_0306 : CodeSupport 6 [6,4,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0032 (by decide +kernel)
theorem bs6_0307 : CodeSupport 6 [6,4,2,2,2,2,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0308 : CodeSupport 6 [6,4,2,2,2,2,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0309 : CodeSupport 6 [6,4,3,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0035 (by decide +kernel)
theorem bs6_0310 : CodeSupport 6 [6,4,3,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0036 (by decide +kernel)
theorem bs6_0311 : CodeSupport 6 [6,4,3,2,2,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0312 : CodeSupport 6 [6,4,3,2,2,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0313 : CodeSupport 6 [6,4,3,2,2,2,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0039 (by decide +kernel)
theorem bs6_0314 : CodeSupport 6 [6,4,3,2,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0040 (by decide +kernel)
theorem bs6_0315 : CodeSupport 6 [6,4,3,3,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0316 : CodeSupport 6 [6,4,3,3,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0317 : CodeSupport 6 [6,4,4,1,1,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0318 : CodeSupport 6 [6,4,4,1,1,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0319 : CodeSupport 6 [6,4,4,3,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0047 (by decide +kernel)
theorem bs6_0320 : CodeSupport 6 [6,4,4,3,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0048 (by decide +kernel)
theorem bs6_0321 : CodeSupport 6 [6,4,4,3,2,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0049 (by decide +kernel)
theorem bs6_0322 : CodeSupport 6 [6,4,4,3,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0050 (by decide +kernel)
theorem bs6_0323 : CodeSupport 6 [6,4,4,3,2,2] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0051 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
