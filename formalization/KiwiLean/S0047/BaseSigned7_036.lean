import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_016
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.BaseSigned6_018
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1296 : CodeSupport 7 [10,6,2,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0558 (by decide +kernel)
theorem bs7_1297 : CodeSupport 7 [10,6,2,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0559 (by decide +kernel)
theorem bs7_1298 : CodeSupport 7 [10,6,2,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0560 (by decide +kernel)
theorem bs7_1299 : CodeSupport 7 [10,6,2,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0561 (by decide +kernel)
theorem bs7_1300 : CodeSupport 7 [10,6,2,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0562 (by decide +kernel)
theorem bs7_1301 : CodeSupport 7 [10,6,2,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0563 (by decide +kernel)
theorem bs7_1302 : CodeSupport 7 [10,6,2,2,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0198 | false=>bs5_0199) (by decide +kernel) true
theorem bs7_1303 : CodeSupport 7 [10,6,2,2,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0198 | false=>bs5_0199) (by decide +kernel) false
theorem bs7_1304 : CodeSupport 7 [10,6,3,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0564 (by decide +kernel)
theorem bs7_1305 : CodeSupport 7 [10,6,3,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0565 (by decide +kernel)
theorem bs7_1306 : CodeSupport 7 [10,6,3,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0568 (by decide +kernel)
theorem bs7_1307 : CodeSupport 7 [10,6,3,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0569 (by decide +kernel)
theorem bs7_1308 : CodeSupport 7 [10,6,3,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0570 (by decide +kernel)
theorem bs7_1309 : CodeSupport 7 [10,6,3,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0571 (by decide +kernel)
theorem bs7_1310 : CodeSupport 7 [10,6,3,3,3,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0578 (by decide +kernel)
theorem bs7_1311 : CodeSupport 7 [10,6,3,3,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0579 (by decide +kernel)
theorem bs7_1312 : CodeSupport 7 [10,6,4,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0582 (by decide +kernel)
theorem bs7_1313 : CodeSupport 7 [10,6,4,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0583 (by decide +kernel)
theorem bs7_1314 : CodeSupport 7 [10,6,5,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0597 (by decide +kernel)
theorem bs7_1315 : CodeSupport 7 [10,6,5,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0598 (by decide +kernel)
theorem bs7_1316 : CodeSupport 7 [10,6,5,5,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1317 : CodeSupport 7 [10,6,5,5,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0608 (by decide +kernel)
theorem bs7_1318 : CodeSupport 7 [10,7,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0627 (by decide +kernel)
theorem bs7_1319 : CodeSupport 7 [10,7,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0628 (by decide +kernel)
theorem bs7_1320 : CodeSupport 7 [10,7,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0635 (by decide +kernel)
theorem bs7_1321 : CodeSupport 7 [10,7,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0636 (by decide +kernel)
theorem bs7_1322 : CodeSupport 7 [10,7,3,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0641 (by decide +kernel)
theorem bs7_1323 : CodeSupport 7 [10,7,3,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0642 (by decide +kernel)
theorem bs7_1324 : CodeSupport 7 [10,7,3,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0643 (by decide +kernel)
theorem bs7_1325 : CodeSupport 7 [10,7,3,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0644 (by decide +kernel)
theorem bs7_1326 : CodeSupport 7 [10,7,3,3,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0647 (by decide +kernel)
theorem bs7_1327 : CodeSupport 7 [10,7,3,3,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0648 (by decide +kernel)
theorem bs7_1328 : CodeSupport 7 [10,7,4,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0657 (by decide +kernel)
theorem bs7_1329 : CodeSupport 7 [10,7,4,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0658 (by decide +kernel)
theorem bs7_1330 : CodeSupport 7 [10,7,4,3,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0661 (by decide +kernel)
theorem bs7_1331 : CodeSupport 7 [10,7,4,3,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0662 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
