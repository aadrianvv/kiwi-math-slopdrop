import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs5_0000 : CodeSupport 5 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  columnCode (m:=5) (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0001 : CodeSupport 5 [2,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0002 : CodeSupport 5 [2,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0003 : CodeSupport 5 [2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0004 : CodeSupport 5 [2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0005 : CodeSupport 5 [2,2,2,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0006 : CodeSupport 5 [2,2,2,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0007 : CodeSupport 5 [2,2,2,2,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0008 : CodeSupport 5 [2,2,2,2,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0009 : CodeSupport 5 [2,2,2,2,2,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0010 : CodeSupport 5 [2,2,2,2,2,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0011 : CodeSupport 5 [3,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0012 : CodeSupport 5 [3,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0013 : CodeSupport 5 [3,2,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0014 : CodeSupport 5 [3,2,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0015 : CodeSupport 5 [3,2,2,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0016 : CodeSupport 5 [3,2,2,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0017 : CodeSupport 5 [3,2,2,2,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0018 : CodeSupport 5 [3,2,2,2,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0019 : CodeSupport 5 [3,2,2,2,2,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0020 : CodeSupport 5 [3,2,2,2,2,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0021 : CodeSupport 5 [3,3,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0022 : CodeSupport 5 [3,3,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0023 : CodeSupport 5 [3,3,2,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0024 : CodeSupport 5 [3,3,2,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0025 : CodeSupport 5 [3,3,2,2,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0026 : CodeSupport 5 [3,3,2,2,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0027 : CodeSupport 5 [4,1,1,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0028 : CodeSupport 5 [4,1,1,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0029 : CodeSupport 5 [4,2,1,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0030 : CodeSupport 5 [4,2,1,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0031 : CodeSupport 5 [4,2,2,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0032 : CodeSupport 5 [4,2,2,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0033 : CodeSupport 5 [4,2,2,2,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0034 : CodeSupport 5 [4,2,2,2,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0035 : CodeSupport 5 [4,3,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true

end
end KiwiLean.S0047.BaseCert
