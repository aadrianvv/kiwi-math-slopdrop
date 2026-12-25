import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0360 : CodeSupport 7 [5,5,5,5,3,2,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) true
theorem bs7_0361 : CodeSupport 7 [5,5,5,5,3,2,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) false
theorem bs7_0362 : CodeSupport 7 [5,5,5,5,4,2,1,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) true
theorem bs7_0363 : CodeSupport 7 [5,5,5,5,4,2,1,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0099 | false=>bs5_0100) (by decide +kernel) false
theorem bs7_0364 : CodeSupport 7 [5,5,5,5,4,3,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0101 | false=>bs5_0102) (by decide +kernel) true
theorem bs7_0365 : CodeSupport 7 [5,5,5,5,4,3,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0101 | false=>bs5_0102) (by decide +kernel) false
theorem bs7_0366 : CodeSupport 7 [5,5,5,5,4,4] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0101 | false=>bs5_0102) (by decide +kernel) true
theorem bs7_0367 : CodeSupport 7 [5,5,5,5,4,4] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0101 | false=>bs5_0102) (by decide +kernel) false
theorem bs7_0368 : CodeSupport 7 [5,5,5,5,5,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0101 | false=>bs5_0102) (by decide +kernel) true
theorem bs7_0369 : CodeSupport 7 [5,5,5,5,5,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0101 | false=>bs5_0102) (by decide +kernel) false
theorem bs7_0370 : CodeSupport 7 [5,5,5,5,5,3] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0101 | false=>bs5_0102) (by decide +kernel) true
theorem bs7_0371 : CodeSupport 7 [5,5,5,5,5,3] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0101 | false=>bs5_0102) (by decide +kernel) false
theorem bs7_0372 : CodeSupport 7 [6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0373 : CodeSupport 7 [6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0374 : CodeSupport 7 [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0375 : CodeSupport 7 [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0376 : CodeSupport 7 [6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0377 : CodeSupport 7 [6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0378 : CodeSupport 7 [6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0379 : CodeSupport 7 [6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0380 : CodeSupport 7 [6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0381 : CodeSupport 7 [6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0382 : CodeSupport 7 [6,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0383 : CodeSupport 7 [6,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0384 : CodeSupport 7 [6,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0385 : CodeSupport 7 [6,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0386 : CodeSupport 7 [6,2,2,2,2,2,2,2,2,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0387 : CodeSupport 7 [6,2,2,2,2,2,2,2,2,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0388 : CodeSupport 7 [6,2,2,2,2,2,2,2,2,2,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0389 : CodeSupport 7 [6,2,2,2,2,2,2,2,2,2,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0390 : CodeSupport 7 [6,2,2,2,2,2,2,2,2,2,2,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0391 : CodeSupport 7 [6,2,2,2,2,2,2,2,2,2,2,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs7_0392 : CodeSupport 7 [6,2,2,2,2,2,2,2,2,2,2,2] true :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) true
theorem bs7_0393 : CodeSupport 7 [6,2,2,2,2,2,2,2,2,2,2,2] false :=
  kernelCode (m:=7) (j:=3) (by decide +kernel) (by decide +kernel) false
theorem bs7_0394 : CodeSupport 7 [6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs7_0395 : CodeSupport 7 [6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=7) (j:=2) (by decide +kernel) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
