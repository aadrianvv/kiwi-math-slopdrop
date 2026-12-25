import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_009
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.BaseSigned6_020
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1548 : CodeSupport 7 [11,9,3,2,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1549 : CodeSupport 7 [11,9,3,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0726 (by decide +kernel)
theorem bs7_1550 : CodeSupport 7 [11,9,4,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1551 : CodeSupport 7 [11,9,4,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0736 (by decide +kernel)
theorem bs7_1552 : CodeSupport 7 [11,9,4,4] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1553 : CodeSupport 7 [11,9,4,4] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0737 (by decide +kernel)
theorem bs7_1554 : CodeSupport 7 [11,9,6,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1555 : CodeSupport 7 [11,9,6,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0742 (by decide +kernel)
theorem bs7_1556 : CodeSupport 7 [11,9,7,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1557 : CodeSupport 7 [11,9,7,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0746 (by decide +kernel)
theorem bs7_1558 : CodeSupport 7 [11,10,3,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1559 : CodeSupport 7 [11,10,3,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0736 (by decide +kernel)
theorem bs7_1560 : CodeSupport 7 [11,10,4,3] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1561 : CodeSupport 7 [11,10,4,3] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0740 (by decide +kernel)
theorem bs7_1562 : CodeSupport 7 [11,10,5,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1563 : CodeSupport 7 [11,10,5,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0742 (by decide +kernel)
theorem bs7_1564 : CodeSupport 7 [11,10,6,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1565 : CodeSupport 7 [11,10,6,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0746 (by decide +kernel)
theorem bs7_1566 : CodeSupport 7 [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0264 (by decide +kernel)
theorem bs7_1567 : CodeSupport 7 [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0153 (by decide +kernel)
theorem bs7_1568 : CodeSupport 7 [12,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0357 (by decide +kernel)
theorem bs7_1569 : CodeSupport 7 [12,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0358 (by decide +kernel)
theorem bs7_1570 : CodeSupport 7 [12,2,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0359 (by decide +kernel)
theorem bs7_1571 : CodeSupport 7 [12,2,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0360 (by decide +kernel)
theorem bs7_1572 : CodeSupport 7 [12,2,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0361 (by decide +kernel)
theorem bs7_1573 : CodeSupport 7 [12,2,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0362 (by decide +kernel)
theorem bs7_1574 : CodeSupport 7 [12,2,2,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0363 (by decide +kernel)
theorem bs7_1575 : CodeSupport 7 [12,2,2,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0364 (by decide +kernel)
theorem bs7_1576 : CodeSupport 7 [12,2,2,2,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0365 (by decide +kernel)
theorem bs7_1577 : CodeSupport 7 [12,2,2,2,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0366 (by decide +kernel)
theorem bs7_1578 : CodeSupport 7 [12,2,2,2,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0367 (by decide +kernel)
theorem bs7_1579 : CodeSupport 7 [12,2,2,2,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0368 (by decide +kernel)
theorem bs7_1580 : CodeSupport 7 [12,2,2,2,2,2,2,2,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0168 (by decide +kernel)
theorem bs7_1581 : CodeSupport 7 [12,2,2,2,2,2,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0169 (by decide +kernel)
theorem bs7_1582 : CodeSupport 7 [12,3,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0450 (by decide +kernel)
theorem bs7_1583 : CodeSupport 7 [12,3,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0451 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
