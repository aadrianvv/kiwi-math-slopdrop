import KiwiLean.S0047.BaseSigned3_000
import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs5_0108 : CodeSupport 5 [6,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0008 (by decide +kernel)
theorem bs5_0109 : CodeSupport 5 [6,2,2,2,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0110 : CodeSupport 5 [6,2,2,2,1,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0111 : CodeSupport 5 [6,2,2,2,2,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0112 : CodeSupport 5 [6,2,2,2,2,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0113 : CodeSupport 5 [6,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0009 (by decide +kernel)
theorem bs5_0114 : CodeSupport 5 [6,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0008 (by decide +kernel)
theorem bs5_0115 : CodeSupport 5 [6,3,2,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0007 (by decide +kernel)
theorem bs5_0116 : CodeSupport 5 [6,3,2,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0008 (by decide +kernel)
theorem bs5_0117 : CodeSupport 5 [6,3,2,2,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0118 : CodeSupport 5 [6,3,2,2,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0119 : CodeSupport 5 [6,3,2,2,2] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0120 : CodeSupport 5 [6,3,2,2,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0121 : CodeSupport 5 [6,3,3,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0122 : CodeSupport 5 [6,3,3,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0010 (by decide +kernel)
theorem bs5_0123 : CodeSupport 5 [6,3,3,2,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0124 : CodeSupport 5 [6,3,3,3] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0125 : CodeSupport 5 [6,3,3,3] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0126 : CodeSupport 5 [6,4,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0013 (by decide +kernel)
theorem bs5_0127 : CodeSupport 5 [6,4,1,1,1,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0128 : CodeSupport 5 [6,4,2,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0129 : CodeSupport 5 [6,4,2,2,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0130 : CodeSupport 5 [6,4,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0131 : CodeSupport 5 [6,4,3,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0016 (by decide +kernel)
theorem bs5_0132 : CodeSupport 5 [6,4,3,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0133 : CodeSupport 5 [6,4,3,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0134 : CodeSupport 5 [6,4,4,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0135 : CodeSupport 5 [6,4,4,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0018 (by decide +kernel)
theorem bs5_0136 : CodeSupport 5 [6,5,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0013 (by decide +kernel)
theorem bs5_0137 : CodeSupport 5 [6,5,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0019 (by decide +kernel)
theorem bs5_0138 : CodeSupport 5 [6,5,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0139 : CodeSupport 5 [6,5,2,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0021 (by decide +kernel)
theorem bs5_0140 : CodeSupport 5 [6,5,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0141 : CodeSupport 5 [6,5,2,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0142 : CodeSupport 5 [6,5,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0143 : CodeSupport 5 [6,5,3,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0023 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
