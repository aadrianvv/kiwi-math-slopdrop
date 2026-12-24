import KiwiLean.S0047.BaseSigned3_000
import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs5_0180 : CodeSupport 5 [8,2,2,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true
theorem bs5_0181 : CodeSupport 5 [8,2,2,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0014 (by decide +kernel)
theorem bs5_0182 : CodeSupport 5 [8,2,2,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0183 : CodeSupport 5 [8,2,2,2,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0184 : CodeSupport 5 [8,3,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0013 (by decide +kernel)
theorem bs5_0185 : CodeSupport 5 [8,3,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0019 (by decide +kernel)
theorem bs5_0186 : CodeSupport 5 [8,3,2,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0021 (by decide +kernel)
theorem bs5_0187 : CodeSupport 5 [8,3,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0188 : CodeSupport 5 [8,3,2,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0189 : CodeSupport 5 [8,3,3,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0023 (by decide +kernel)
theorem bs5_0190 : CodeSupport 5 [8,4,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0024 (by decide +kernel)
theorem bs5_0191 : CodeSupport 5 [8,5,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)
theorem bs5_0192 : CodeSupport 5 [8,6,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)
theorem bs5_0193 : CodeSupport 5 [9,1,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0013 (by decide +kernel)
theorem bs5_0194 : CodeSupport 5 [9,1,1,1,1,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0195 : CodeSupport 5 [9,2,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0013 (by decide +kernel)
theorem bs5_0196 : CodeSupport 5 [9,2,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0019 (by decide +kernel)
theorem bs5_0197 : CodeSupport 5 [9,2,2,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0021 (by decide +kernel)
theorem bs5_0198 : CodeSupport 5 [9,2,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs5_0199 : CodeSupport 5 [9,2,2,2] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false
theorem bs5_0200 : CodeSupport 5 [9,3,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0024 (by decide +kernel)
theorem bs5_0201 : CodeSupport 5 [9,3,3] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0023 (by decide +kernel)
theorem bs5_0202 : CodeSupport 5 [9,4,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)
theorem bs5_0203 : CodeSupport 5 [9,4,2] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0025 (by decide +kernel)
theorem bs5_0204 : CodeSupport 5 [9,5,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)
theorem bs5_0205 : CodeSupport 5 [10,1,1,1,1,1] true :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0013 (by decide +kernel)
theorem bs5_0206 : CodeSupport 5 [10,1,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0019 (by decide +kernel)
theorem bs5_0207 : CodeSupport 5 [10,2,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0024 (by decide +kernel)
theorem bs5_0208 : CodeSupport 5 [10,2,2,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0025 (by decide +kernel)
theorem bs5_0209 : CodeSupport 5 [10,3,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)
theorem bs5_0210 : CodeSupport 5 [10,4,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)
theorem bs5_0211 : CodeSupport 5 [11,1,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0024 (by decide +kernel)
theorem bs5_0212 : CodeSupport 5 [11,2,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)
theorem bs5_0213 : CodeSupport 5 [11,2,2] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0025 (by decide +kernel)
theorem bs5_0214 : CodeSupport 5 [11,3,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)
theorem bs5_0215 : CodeSupport 5 [12,1,1,1] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0026 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
