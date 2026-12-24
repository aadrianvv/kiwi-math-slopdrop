import KiwiLean.S0047.BaseSigned3_000
import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs5_0144 : CodeSupport 5 [6,5,4] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0145 : CodeSupport 5 [6,5,4] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0018 (by decide +kernel)
theorem bs5_0146 : CodeSupport 5 [6,6,3] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0147 : CodeSupport 5 [6,6,3] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0023 (by decide +kernel)
theorem bs5_0148 : CodeSupport 5 [7,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0005 (by decide +kernel)
theorem bs5_0149 : CodeSupport 5 [7,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0006 (by decide +kernel)
theorem bs5_0150 : CodeSupport 5 [7,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0009 (by decide +kernel)
theorem bs5_0151 : CodeSupport 5 [7,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0008 (by decide +kernel)
theorem bs5_0152 : CodeSupport 5 [7,2,2,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0007 (by decide +kernel)
theorem bs5_0153 : CodeSupport 5 [7,2,2,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0008 (by decide +kernel)
theorem bs5_0154 : CodeSupport 5 [7,2,2,2,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0155 : CodeSupport 5 [7,2,2,2,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0156 : CodeSupport 5 [7,2,2,2,2] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0157 : CodeSupport 5 [7,2,2,2,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0158 : CodeSupport 5 [7,3,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0013 (by decide +kernel)
theorem bs5_0159 : CodeSupport 5 [7,3,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0008 (by decide +kernel)
theorem bs5_0160 : CodeSupport 5 [7,3,2,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0161 : CodeSupport 5 [7,3,2,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0014 (by decide +kernel)
theorem bs5_0162 : CodeSupport 5 [7,3,2,2,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0163 : CodeSupport 5 [7,3,3,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0016 (by decide +kernel)
theorem bs5_0164 : CodeSupport 5 [7,3,3,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0165 : CodeSupport 5 [7,3,3,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0166 : CodeSupport 5 [7,4,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0013 (by decide +kernel)
theorem bs5_0167 : CodeSupport 5 [7,4,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0019 (by decide +kernel)
theorem bs5_0168 : CodeSupport 5 [7,4,2,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0021 (by decide +kernel)
theorem bs5_0169 : CodeSupport 5 [7,4,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0170 : CodeSupport 5 [7,4,2,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0171 : CodeSupport 5 [7,4,3,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0023 (by decide +kernel)
theorem bs5_0172 : CodeSupport 5 [7,5,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0024 (by decide +kernel)
theorem bs5_0173 : CodeSupport 5 [7,5,3] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0023 (by decide +kernel)
theorem bs5_0174 : CodeSupport 5 [7,6,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0025 (by decide +kernel)
theorem bs5_0175 : CodeSupport 5 [7,6,2] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0025 (by decide +kernel)
theorem bs5_0176 : CodeSupport 5 [8,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0009 (by decide +kernel)
theorem bs5_0177 : CodeSupport 5 [8,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0006 (by decide +kernel)
theorem bs5_0178 : CodeSupport 5 [8,2,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0013 (by decide +kernel)
theorem bs5_0179 : CodeSupport 5 [8,2,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0008 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
