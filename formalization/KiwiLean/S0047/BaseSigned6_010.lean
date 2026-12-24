import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0360 : CodeSupport 6 [7,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0012 (by decide +kernel)
theorem bs6_0361 : CodeSupport 6 [7,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0013 (by decide +kernel)
theorem bs6_0362 : CodeSupport 6 [7,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0014 (by decide +kernel)
theorem bs6_0363 : CodeSupport 6 [7,2,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0015 (by decide +kernel)
theorem bs6_0364 : CodeSupport 6 [7,2,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0016 (by decide +kernel)
theorem bs6_0365 : CodeSupport 6 [7,2,2,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0017 (by decide +kernel)
theorem bs6_0366 : CodeSupport 6 [7,2,2,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0018 (by decide +kernel)
theorem bs6_0367 : CodeSupport 6 [7,2,2,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0019 (by decide +kernel)
theorem bs6_0368 : CodeSupport 6 [7,2,2,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0020 (by decide +kernel)
theorem bs6_0369 : CodeSupport 6 [7,3,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0027 (by decide +kernel)
theorem bs6_0370 : CodeSupport 6 [7,3,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0028 (by decide +kernel)
theorem bs6_0371 : CodeSupport 6 [7,3,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0029 (by decide +kernel)
theorem bs6_0372 : CodeSupport 6 [7,3,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0030 (by decide +kernel)
theorem bs6_0373 : CodeSupport 6 [7,3,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0031 (by decide +kernel)
theorem bs6_0374 : CodeSupport 6 [7,3,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0032 (by decide +kernel)
theorem bs6_0375 : CodeSupport 6 [7,3,2,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0033 (by decide +kernel)
theorem bs6_0376 : CodeSupport 6 [7,3,2,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0034 (by decide +kernel)
theorem bs6_0377 : CodeSupport 6 [7,3,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0019 (by decide +kernel)
theorem bs6_0378 : CodeSupport 6 [7,3,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0020 (by decide +kernel)
theorem bs6_0379 : CodeSupport 6 [7,3,3,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0035 (by decide +kernel)
theorem bs6_0380 : CodeSupport 6 [7,3,3,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0036 (by decide +kernel)
theorem bs6_0381 : CodeSupport 6 [7,3,3,2,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0025 (by decide +kernel)
theorem bs6_0382 : CodeSupport 6 [7,3,3,2,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0026 (by decide +kernel)
theorem bs6_0383 : CodeSupport 6 [7,3,3,3,1,1,1,1,1] true :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) true
theorem bs6_0384 : CodeSupport 6 [7,3,3,3,1,1,1,1,1] false :=
  fourCode (m:=4) (by decide) (by decide +kernel) (fun | true=>bs4_0007 | false=>bs4_0008) (by decide +kernel) false
theorem bs6_0385 : CodeSupport 6 [7,3,3,3,2,2,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0041 (by decide +kernel)
theorem bs6_0386 : CodeSupport 6 [7,3,3,3,2,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0042 (by decide +kernel)
theorem bs6_0387 : CodeSupport 6 [7,3,3,3,3,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0043 (by decide +kernel)
theorem bs6_0388 : CodeSupport 6 [7,3,3,3,3,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0044 (by decide +kernel)
theorem bs6_0389 : CodeSupport 6 [7,3,3,3,3,2] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0045 (by decide +kernel)
theorem bs6_0390 : CodeSupport 6 [7,3,3,3,3,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0046 (by decide +kernel)
theorem bs6_0391 : CodeSupport 6 [7,4,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0057 (by decide +kernel)
theorem bs6_0392 : CodeSupport 6 [7,4,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0030 (by decide +kernel)
theorem bs6_0393 : CodeSupport 6 [7,4,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0058 (by decide +kernel)
theorem bs6_0394 : CodeSupport 6 [7,4,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0059 (by decide +kernel)
theorem bs6_0395 : CodeSupport 6 [7,4,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0060 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
