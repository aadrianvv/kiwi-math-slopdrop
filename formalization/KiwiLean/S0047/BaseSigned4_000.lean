import KiwiLean.S0047.BaseSigned3_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs4_0000 : CodeSupport 4 [1,1,1,1,1,1,1,1,1,1] true :=
  columnCode (m:=4) (by decide) (by decide +kernel) (by decide +kernel)
theorem bs4_0001 : CodeSupport 4 [2,1,1,1,1,1,1,1,1] true :=
  kernelCode (m:=4) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs4_0002 : CodeSupport 4 [2,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=4) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs4_0003 : CodeSupport 4 [2,2,1,1,1,1,1,1] true :=
  kernelCode (m:=4) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs4_0004 : CodeSupport 4 [2,2,1,1,1,1,1,1] false :=
  kernelCode (m:=4) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs4_0005 : CodeSupport 4 [3,1,1,1,1,1,1,1] true :=
  kernelCode (m:=4) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs4_0006 : CodeSupport 4 [3,1,1,1,1,1,1,1] false :=
  kernelCode (m:=4) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs4_0007 : CodeSupport 4 [3,2,1,1,1,1,1] true :=
  kernelCode (m:=4) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs4_0008 : CodeSupport 4 [3,2,1,1,1,1,1] false :=
  kernelCode (m:=4) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs4_0009 : CodeSupport 4 [4,1,1,1,1,1,1] true :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0000 (by decide +kernel)
theorem bs4_0010 : CodeSupport 4 [4,3,1,1,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0001 (by decide +kernel)
theorem bs4_0011 : CodeSupport 4 [4,4,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs4_0012 : CodeSupport 4 [4,4,1,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0003 (by decide +kernel)
theorem bs4_0013 : CodeSupport 4 [5,1,1,1,1,1] true :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0000 (by decide +kernel)
theorem bs4_0014 : CodeSupport 4 [5,2,1,1,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0001 (by decide +kernel)
theorem bs4_0015 : CodeSupport 4 [5,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs4_0016 : CodeSupport 4 [5,3,1,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0003 (by decide +kernel)
theorem bs4_0017 : CodeSupport 4 [5,4,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs4_0018 : CodeSupport 4 [5,4,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0003 (by decide +kernel)
theorem bs4_0019 : CodeSupport 4 [6,1,1,1,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0001 (by decide +kernel)
theorem bs4_0020 : CodeSupport 4 [6,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs4_0021 : CodeSupport 4 [6,2,1,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0003 (by decide +kernel)
theorem bs4_0022 : CodeSupport 4 [6,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs4_0023 : CodeSupport 4 [6,3,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0003 (by decide +kernel)
theorem bs4_0024 : CodeSupport 4 [7,1,1,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0003 (by decide +kernel)
theorem bs4_0025 : CodeSupport 4 [7,2,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0003 (by decide +kernel)
theorem bs4_0026 : CodeSupport 4 [8,1,1] false :=
  horizontalCode (m:=3) (by decide +kernel) bs3_0003 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
