import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0324 : CodeSupport 6 [6,4,4,3,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0052 (by decide +kernel)
theorem bs6_0325 : CodeSupport 6 [6,4,4,4,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0053 (by decide +kernel)
theorem bs6_0326 : CodeSupport 6 [6,4,4,4,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0054 (by decide +kernel)
theorem bs6_0327 : CodeSupport 6 [6,5,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0057 (by decide +kernel)
theorem bs6_0328 : CodeSupport 6 [6,5,1,1,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0005 | false=>bs4_0006) (by decide +kernel) false
theorem bs6_0329 : CodeSupport 6 [6,5,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0058 (by decide +kernel)
theorem bs6_0330 : CodeSupport 6 [6,5,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0059 (by decide +kernel)
theorem bs6_0331 : CodeSupport 6 [6,5,2,2,2,2,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0062 (by decide +kernel)
theorem bs6_0332 : CodeSupport 6 [6,5,2,2,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0063 (by decide +kernel)
theorem bs6_0333 : CodeSupport 6 [6,5,3,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0064 (by decide +kernel)
theorem bs6_0334 : CodeSupport 6 [6,5,3,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0065 (by decide +kernel)
theorem bs6_0335 : CodeSupport 6 [6,5,4,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0078 (by decide +kernel)
theorem bs6_0336 : CodeSupport 6 [6,5,4,1,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0337 : CodeSupport 6 [6,5,4,2,2,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0079 (by decide +kernel)
theorem bs6_0338 : CodeSupport 6 [6,5,4,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0080 (by decide +kernel)
theorem bs6_0339 : CodeSupport 6 [6,5,4,2,2,2] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0081 (by decide +kernel)
theorem bs6_0340 : CodeSupport 6 [6,5,4,2,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0082 (by decide +kernel)
theorem bs6_0341 : CodeSupport 6 [6,5,4,3,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0342 : CodeSupport 6 [6,5,4,3,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0086 (by decide +kernel)
theorem bs6_0343 : CodeSupport 6 [6,5,4,4,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0344 : CodeSupport 6 [6,5,4,4,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0088 (by decide +kernel)
theorem bs6_0345 : CodeSupport 6 [6,5,5,3,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0096 (by decide +kernel)
theorem bs6_0346 : CodeSupport 6 [6,5,5,3,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0098 (by decide +kernel)
theorem bs6_0347 : CodeSupport 6 [6,6,3,2,2,2] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0119 (by decide +kernel)
theorem bs6_0348 : CodeSupport 6 [6,6,3,2,2,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0120 (by decide +kernel)
theorem bs6_0349 : CodeSupport 6 [6,6,4,2,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0350 : CodeSupport 6 [6,6,4,2,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0129 (by decide +kernel)
theorem bs6_0351 : CodeSupport 6 [6,6,4,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0352 : CodeSupport 6 [6,6,4,3,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0131 (by decide +kernel)
theorem bs6_0353 : CodeSupport 6 [6,6,5,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0136 (by decide +kernel)
theorem bs6_0354 : CodeSupport 6 [6,6,5,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0137 (by decide +kernel)
theorem bs6_0355 : CodeSupport 6 [6,6,5,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0356 : CodeSupport 6 [6,6,5,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0139 (by decide +kernel)
theorem bs6_0357 : CodeSupport 6 [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0001 (by decide +kernel)
theorem bs6_0358 : CodeSupport 6 [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0002 (by decide +kernel)
theorem bs6_0359 : CodeSupport 6 [7,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0011 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
