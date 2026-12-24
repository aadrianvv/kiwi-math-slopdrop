import KiwiLean.S0047.BaseSigned3_000
import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs5_0036 : CodeSupport 5 [4,3,1,1,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0037 : CodeSupport 5 [4,3,2,1,1,1,1,1,1] true :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) true
theorem bs5_0038 : CodeSupport 5 [4,3,2,1,1,1,1,1,1] false :=
  kernelCode (m:=5) (j:=2) (by decide +kernel) (by decide +kernel) false
theorem bs5_0039 : CodeSupport 5 [4,3,2,2,2,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0040 : CodeSupport 5 [4,3,2,2,2,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0041 : CodeSupport 5 [4,3,3,2,2,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0042 : CodeSupport 5 [4,3,3,2,2,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0043 : CodeSupport 5 [4,3,3,3,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0044 : CodeSupport 5 [4,3,3,3,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0045 : CodeSupport 5 [4,3,3,3,2] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0046 : CodeSupport 5 [4,3,3,3,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0047 : CodeSupport 5 [4,4,3,1,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0048 : CodeSupport 5 [4,4,3,1,1,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0049 : CodeSupport 5 [4,4,3,2,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0050 : CodeSupport 5 [4,4,3,2,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0051 : CodeSupport 5 [4,4,3,2,2] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0052 : CodeSupport 5 [4,4,3,2,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0053 : CodeSupport 5 [4,4,4,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0054 : CodeSupport 5 [4,4,4,1,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0055 : CodeSupport 5 [4,4,4,3] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0056 : CodeSupport 5 [4,4,4,3] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0057 : CodeSupport 5 [5,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0000 (by decide +kernel)
theorem bs5_0058 : CodeSupport 5 [5,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0001 (by decide +kernel)
theorem bs5_0059 : CodeSupport 5 [5,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0002 (by decide +kernel)
theorem bs5_0060 : CodeSupport 5 [5,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0003 (by decide +kernel)
theorem bs5_0061 : CodeSupport 5 [5,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0004 (by decide +kernel)
theorem bs5_0062 : CodeSupport 5 [5,2,2,2,2,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0063 : CodeSupport 5 [5,2,2,2,2,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0064 : CodeSupport 5 [5,3,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0005 (by decide +kernel)
theorem bs5_0065 : CodeSupport 5 [5,3,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0006 (by decide +kernel)
theorem bs5_0066 : CodeSupport 5 [5,3,2,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0007 (by decide +kernel)
theorem bs5_0067 : CodeSupport 5 [5,3,2,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0008 (by decide +kernel)
theorem bs5_0068 : CodeSupport 5 [5,3,2,2,2,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0069 : CodeSupport 5 [5,3,2,2,2,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0070 : CodeSupport 5 [5,3,3,1,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0071 : CodeSupport 5 [5,3,3,1,1,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false

end
end KiwiLean.S0047.BaseCert
