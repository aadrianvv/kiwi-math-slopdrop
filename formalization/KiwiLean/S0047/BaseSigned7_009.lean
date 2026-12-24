import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0324 : CodeSupport 7 [5,5,4,4,2,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0081 | false=>bs5_0082) (by decide +kernel) true
theorem bs7_0325 : CodeSupport 7 [5,5,4,4,2,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0081 | false=>bs5_0082) (by decide +kernel) false
theorem bs7_0326 : CodeSupport 7 [5,5,4,4,3,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) true
theorem bs7_0327 : CodeSupport 7 [5,5,4,4,3,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) false
theorem bs7_0328 : CodeSupport 7 [5,5,4,4,3,2,2,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0091 | false=>bs5_0092) (by decide +kernel) true
theorem bs7_0329 : CodeSupport 7 [5,5,4,4,3,2,2,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0091 | false=>bs5_0092) (by decide +kernel) false
theorem bs7_0330 : CodeSupport 7 [5,5,4,4,3,2,2,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0093 | false=>bs5_0094) (by decide +kernel) true
theorem bs7_0331 : CodeSupport 7 [5,5,4,4,3,2,2,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0093 | false=>bs5_0094) (by decide +kernel) false
theorem bs7_0332 : CodeSupport 7 [5,5,4,4,4,3,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0095 | false=>bs5_0096) (by decide +kernel) true
theorem bs7_0333 : CodeSupport 7 [5,5,4,4,4,3,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0095 | false=>bs5_0096) (by decide +kernel) false
theorem bs7_0334 : CodeSupport 7 [5,5,4,4,4,3,3] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) true
theorem bs7_0335 : CodeSupport 7 [5,5,4,4,4,3,3] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) false
theorem bs7_0336 : CodeSupport 7 [5,5,4,4,4,4,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) true
theorem bs7_0337 : CodeSupport 7 [5,5,4,4,4,4,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) false
theorem bs7_0338 : CodeSupport 7 [5,5,5,3,2,2,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) true
theorem bs7_0339 : CodeSupport 7 [5,5,5,3,2,2,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) false
theorem bs7_0340 : CodeSupport 7 [5,5,5,3,2,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0081 | false=>bs5_0082) (by decide +kernel) true
theorem bs7_0341 : CodeSupport 7 [5,5,5,3,2,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0081 | false=>bs5_0082) (by decide +kernel) false
theorem bs7_0342 : CodeSupport 7 [5,5,5,4,1,1,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0064 | false=>bs5_0065) (by decide +kernel) true
theorem bs7_0343 : CodeSupport 7 [5,5,5,4,1,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0064 | false=>bs5_0065) (by decide +kernel) false
theorem bs7_0344 : CodeSupport 7 [5,5,5,4,3,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0097 | false=>bs5_0098) (by decide +kernel) true
theorem bs7_0345 : CodeSupport 7 [5,5,5,4,3,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0097 | false=>bs5_0098) (by decide +kernel) false
theorem bs7_0346 : CodeSupport 7 [5,5,5,4,3,3,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0095 | false=>bs5_0096) (by decide +kernel) true
theorem bs7_0347 : CodeSupport 7 [5,5,5,4,3,3,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0095 | false=>bs5_0096) (by decide +kernel) false
theorem bs7_0348 : CodeSupport 7 [5,5,5,4,3,3,3] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0101 | false=>bs5_0102) (by decide +kernel) true
theorem bs7_0349 : CodeSupport 7 [5,5,5,4,3,3,3] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0101 | false=>bs5_0102) (by decide +kernel) false
theorem bs7_0350 : CodeSupport 7 [5,5,5,4,4,2,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) true
theorem bs7_0351 : CodeSupport 7 [5,5,5,4,4,2,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) false
theorem bs7_0352 : CodeSupport 7 [5,5,5,4,4,3,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) true
theorem bs7_0353 : CodeSupport 7 [5,5,5,4,4,3,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) false
theorem bs7_0354 : CodeSupport 7 [5,5,5,5,1,1,1,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) true
theorem bs7_0355 : CodeSupport 7 [5,5,5,5,1,1,1,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0066 | false=>bs5_0067) (by decide +kernel) false
theorem bs7_0356 : CodeSupport 7 [5,5,5,5,3,1,1,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0091 | false=>bs5_0092) (by decide +kernel) true
theorem bs7_0357 : CodeSupport 7 [5,5,5,5,3,1,1,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0091 | false=>bs5_0092) (by decide +kernel) false
theorem bs7_0358 : CodeSupport 7 [5,5,5,5,3,2,1,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0095 | false=>bs5_0096) (by decide +kernel) true
theorem bs7_0359 : CodeSupport 7 [5,5,5,5,3,2,1,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0095 | false=>bs5_0096) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
