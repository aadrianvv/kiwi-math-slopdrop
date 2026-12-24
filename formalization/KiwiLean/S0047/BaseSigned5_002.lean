import KiwiLean.S0047.BaseSigned3_000
import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs5_0072 : CodeSupport 5 [5,3,3,2,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0073 : CodeSupport 5 [5,3,3,2,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0074 : CodeSupport 5 [5,3,3,2,2] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0075 : CodeSupport 5 [5,3,3,2,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0076 : CodeSupport 5 [5,3,3,3,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0077 : CodeSupport 5 [5,3,3,3,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0078 : CodeSupport 5 [5,4,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0009 (by decide +kernel)
theorem bs5_0079 : CodeSupport 5 [5,4,2,2,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0080 : CodeSupport 5 [5,4,2,2,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0081 : CodeSupport 5 [5,4,2,2,2] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0082 : CodeSupport 5 [5,4,2,2,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0083 : CodeSupport 5 [5,4,3,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0084 : CodeSupport 5 [5,4,3,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0010 (by decide +kernel)
theorem bs5_0085 : CodeSupport 5 [5,4,3,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0086 : CodeSupport 5 [5,4,3,2,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0087 : CodeSupport 5 [5,4,4,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0088 : CodeSupport 5 [5,4,4,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0012 (by decide +kernel)
theorem bs5_0089 : CodeSupport 5 [5,4,4,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0090 : CodeSupport 5 [5,4,4,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0091 : CodeSupport 5 [5,5,2,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0092 : CodeSupport 5 [5,5,2,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0014 (by decide +kernel)
theorem bs5_0093 : CodeSupport 5 [5,5,2,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0094 : CodeSupport 5 [5,5,2,2,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0095 : CodeSupport 5 [5,5,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0096 : CodeSupport 5 [5,5,3,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0016 (by decide +kernel)
theorem bs5_0097 : CodeSupport 5 [5,5,3,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0098 : CodeSupport 5 [5,5,3,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0099 : CodeSupport 5 [5,5,4,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0100 : CodeSupport 5 [5,5,4,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0018 (by decide +kernel)
theorem bs5_0101 : CodeSupport 5 [5,5,5] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0102 : CodeSupport 5 [5,5,5] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0103 : CodeSupport 5 [6,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0001 (by decide +kernel)
theorem bs5_0104 : CodeSupport 5 [6,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0002 (by decide +kernel)
theorem bs5_0105 : CodeSupport 5 [6,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0005 (by decide +kernel)
theorem bs5_0106 : CodeSupport 5 [6,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0006 (by decide +kernel)
theorem bs5_0107 : CodeSupport 5 [6,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0007 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
