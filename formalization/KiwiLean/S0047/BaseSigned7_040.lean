import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_016
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1440 : CodeSupport 7 [11,5,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0556 (by decide +kernel)
theorem bs7_1441 : CodeSupport 7 [11,5,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0557 (by decide +kernel)
theorem bs7_1442 : CodeSupport 7 [11,5,2,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0558 (by decide +kernel)
theorem bs7_1443 : CodeSupport 7 [11,5,2,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0559 (by decide +kernel)
theorem bs7_1444 : CodeSupport 7 [11,5,2,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0562 (by decide +kernel)
theorem bs7_1445 : CodeSupport 7 [11,5,2,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0563 (by decide +kernel)
theorem bs7_1446 : CodeSupport 7 [11,5,2,2,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0198 | false=>bs5_0199) (by decide +kernel) true
theorem bs7_1447 : CodeSupport 7 [11,5,2,2,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0198 | false=>bs5_0199) (by decide +kernel) false
theorem bs7_1448 : CodeSupport 7 [11,5,3,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0568 (by decide +kernel)
theorem bs7_1449 : CodeSupport 7 [11,5,3,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0569 (by decide +kernel)
theorem bs7_1450 : CodeSupport 7 [11,5,3,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0572 (by decide +kernel)
theorem bs7_1451 : CodeSupport 7 [11,5,3,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0573 (by decide +kernel)
theorem bs7_1452 : CodeSupport 7 [11,5,3,3,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0574 (by decide +kernel)
theorem bs7_1453 : CodeSupport 7 [11,5,3,3,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0575 (by decide +kernel)
theorem bs7_1454 : CodeSupport 7 [11,5,3,3,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0576 (by decide +kernel)
theorem bs7_1455 : CodeSupport 7 [11,5,3,3,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0577 (by decide +kernel)
theorem bs7_1456 : CodeSupport 7 [11,5,3,3,3,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0578 (by decide +kernel)
theorem bs7_1457 : CodeSupport 7 [11,5,3,3,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0579 (by decide +kernel)
theorem bs7_1458 : CodeSupport 7 [11,5,3,3,3,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1459 : CodeSupport 7 [11,5,3,3,3,2,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0580 (by decide +kernel)
theorem bs7_1460 : CodeSupport 7 [11,5,4,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0582 (by decide +kernel)
theorem bs7_1461 : CodeSupport 7 [11,5,4,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0583 (by decide +kernel)
theorem bs7_1462 : CodeSupport 7 [11,5,4,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0584 (by decide +kernel)
theorem bs7_1463 : CodeSupport 7 [11,5,4,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0585 (by decide +kernel)
theorem bs7_1464 : CodeSupport 7 [11,5,4,3,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0590 (by decide +kernel)
theorem bs7_1465 : CodeSupport 7 [11,5,4,3,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0591 (by decide +kernel)
theorem bs7_1466 : CodeSupport 7 [11,5,4,3,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1467 : CodeSupport 7 [11,5,4,3,3,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0592 (by decide +kernel)
theorem bs7_1468 : CodeSupport 7 [11,5,4,4,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0594 (by decide +kernel)
theorem bs7_1469 : CodeSupport 7 [11,5,4,4,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0595 (by decide +kernel)
theorem bs7_1470 : CodeSupport 7 [11,5,4,4,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1471 : CodeSupport 7 [11,5,4,4,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0596 (by decide +kernel)
theorem bs7_1472 : CodeSupport 7 [11,6,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0627 (by decide +kernel)
theorem bs7_1473 : CodeSupport 7 [11,6,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0628 (by decide +kernel)
theorem bs7_1474 : CodeSupport 7 [11,6,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0629 (by decide +kernel)
theorem bs7_1475 : CodeSupport 7 [11,6,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0630 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
