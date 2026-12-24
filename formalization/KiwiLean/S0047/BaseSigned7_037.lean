import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.BaseSigned6_018
import KiwiLean.S0047.BaseSigned6_019
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1332 : CodeSupport 7 [10,7,5,3,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1333 : CodeSupport 7 [10,7,5,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0670 (by decide +kernel)
theorem bs7_1334 : CodeSupport 7 [10,7,5,4,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1335 : CodeSupport 7 [10,7,5,4,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0671 (by decide +kernel)
theorem bs7_1336 : CodeSupport 7 [10,7,7,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1337 : CodeSupport 7 [10,7,7,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0682 (by decide +kernel)
theorem bs7_1338 : CodeSupport 7 [10,8,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0629 (by decide +kernel)
theorem bs7_1339 : CodeSupport 7 [10,8,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0630 (by decide +kernel)
theorem bs7_1340 : CodeSupport 7 [10,8,3,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0653 (by decide +kernel)
theorem bs7_1341 : CodeSupport 7 [10,8,3,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0654 (by decide +kernel)
theorem bs7_1342 : CodeSupport 7 [10,8,4,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0665 (by decide +kernel)
theorem bs7_1343 : CodeSupport 7 [10,8,4,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0666 (by decide +kernel)
theorem bs7_1344 : CodeSupport 7 [10,8,4,2,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1345 : CodeSupport 7 [10,8,4,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0668 (by decide +kernel)
theorem bs7_1346 : CodeSupport 7 [10,9,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0665 (by decide +kernel)
theorem bs7_1347 : CodeSupport 7 [10,9,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0666 (by decide +kernel)
theorem bs7_1348 : CodeSupport 7 [10,9,3,3,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1349 : CodeSupport 7 [10,9,3,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0670 (by decide +kernel)
theorem bs7_1350 : CodeSupport 7 [10,10,2,2,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1351 : CodeSupport 7 [10,10,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0668 (by decide +kernel)
theorem bs7_1352 : CodeSupport 7 [10,10,5,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1353 : CodeSupport 7 [10,10,5,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0686 (by decide +kernel)
theorem bs7_1354 : CodeSupport 7 [10,10,6,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1355 : CodeSupport 7 [10,10,6,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0689 (by decide +kernel)
theorem bs7_1356 : CodeSupport 7 [10,10,7,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1357 : CodeSupport 7 [10,10,7,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0690 (by decide +kernel)
theorem bs7_1358 : CodeSupport 7 [10,10,8] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1359 : CodeSupport 7 [10,10,8] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0690 (by decide +kernel)
theorem bs7_1360 : CodeSupport 7 [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0152 (by decide +kernel)
theorem bs7_1361 : CodeSupport 7 [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0153 (by decide +kernel)
theorem bs7_1362 : CodeSupport 7 [11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0264 (by decide +kernel)
theorem bs7_1363 : CodeSupport 7 [11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0155 (by decide +kernel)
theorem bs7_1364 : CodeSupport 7 [11,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0265 (by decide +kernel)
theorem bs7_1365 : CodeSupport 7 [11,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0266 (by decide +kernel)
theorem bs7_1366 : CodeSupport 7 [11,2,2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0267 (by decide +kernel)
theorem bs7_1367 : CodeSupport 7 [11,2,2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0268 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
