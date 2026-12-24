import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.BaseSigned6_005
import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.BaseSigned6_013
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_016
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1584 : CodeSupport 7 [12,3,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0452 (by decide +kernel)
theorem bs7_1585 : CodeSupport 7 [12,3,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0453 (by decide +kernel)
theorem bs7_1586 : CodeSupport 7 [12,3,2,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0456 (by decide +kernel)
theorem bs7_1587 : CodeSupport 7 [12,3,2,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0457 (by decide +kernel)
theorem bs7_1588 : CodeSupport 7 [12,3,2,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0460 (by decide +kernel)
theorem bs7_1589 : CodeSupport 7 [12,3,2,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0461 (by decide +kernel)
theorem bs7_1590 : CodeSupport 7 [12,3,2,2,2,2,2,2,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0182 (by decide +kernel)
theorem bs7_1591 : CodeSupport 7 [12,3,2,2,2,2,2,2,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0183 (by decide +kernel)
theorem bs7_1592 : CodeSupport 7 [12,3,3,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0462 (by decide +kernel)
theorem bs7_1593 : CodeSupport 7 [12,3,3,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0463 (by decide +kernel)
theorem bs7_1594 : CodeSupport 7 [12,3,3,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0466 (by decide +kernel)
theorem bs7_1595 : CodeSupport 7 [12,3,3,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0467 (by decide +kernel)
theorem bs7_1596 : CodeSupport 7 [12,3,3,3,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0472 (by decide +kernel)
theorem bs7_1597 : CodeSupport 7 [12,3,3,3,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0473 (by decide +kernel)
theorem bs7_1598 : CodeSupport 7 [12,3,3,3,3,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0476 (by decide +kernel)
theorem bs7_1599 : CodeSupport 7 [12,3,3,3,3,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0477 (by decide +kernel)
theorem bs7_1600 : CodeSupport 7 [12,3,3,3,3,2,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0478 (by decide +kernel)
theorem bs7_1601 : CodeSupport 7 [12,3,3,3,3,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0479 (by decide +kernel)
theorem bs7_1602 : CodeSupport 7 [12,3,3,3,3,3,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0480 (by decide +kernel)
theorem bs7_1603 : CodeSupport 7 [12,3,3,3,3,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0481 (by decide +kernel)
theorem bs7_1604 : CodeSupport 7 [12,4,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0552 (by decide +kernel)
theorem bs7_1605 : CodeSupport 7 [12,4,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0553 (by decide +kernel)
theorem bs7_1606 : CodeSupport 7 [12,4,2,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0558 (by decide +kernel)
theorem bs7_1607 : CodeSupport 7 [12,4,2,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0559 (by decide +kernel)
theorem bs7_1608 : CodeSupport 7 [12,4,2,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0562 (by decide +kernel)
theorem bs7_1609 : CodeSupport 7 [12,4,2,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0563 (by decide +kernel)
theorem bs7_1610 : CodeSupport 7 [12,4,2,2,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0198 | false=>bs5_0199) (by decide +kernel) true
theorem bs7_1611 : CodeSupport 7 [12,4,2,2,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0198 | false=>bs5_0199) (by decide +kernel) false
theorem bs7_1612 : CodeSupport 7 [12,4,3,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0568 (by decide +kernel)
theorem bs7_1613 : CodeSupport 7 [12,4,3,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0569 (by decide +kernel)
theorem bs7_1614 : CodeSupport 7 [12,4,3,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0572 (by decide +kernel)
theorem bs7_1615 : CodeSupport 7 [12,4,3,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0573 (by decide +kernel)
theorem bs7_1616 : CodeSupport 7 [12,4,3,3,3,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0578 (by decide +kernel)
theorem bs7_1617 : CodeSupport 7 [12,4,3,3,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0579 (by decide +kernel)
theorem bs7_1618 : CodeSupport 7 [12,4,3,3,3,3] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1619 : CodeSupport 7 [12,4,3,3,3,3] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0581 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
