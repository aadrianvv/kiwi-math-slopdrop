import KiwiLean.S0047.BaseSigned6_016
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.BaseSigned6_018
import KiwiLean.S0047.BaseSigned6_019
import KiwiLean.S0047.BaseSigned6_020
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1620 : CodeSupport 7 [12,4,4,3,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1621 : CodeSupport 7 [12,4,4,3,3,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0592 (by decide +kernel)
theorem bs7_1622 : CodeSupport 7 [12,4,4,3,3,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1623 : CodeSupport 7 [12,4,4,3,3,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0593 (by decide +kernel)
theorem bs7_1624 : CodeSupport 7 [12,5,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0627 (by decide +kernel)
theorem bs7_1625 : CodeSupport 7 [12,5,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0628 (by decide +kernel)
theorem bs7_1626 : CodeSupport 7 [12,5,2,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0633 (by decide +kernel)
theorem bs7_1627 : CodeSupport 7 [12,5,2,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0634 (by decide +kernel)
theorem bs7_1628 : CodeSupport 7 [12,5,3,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0643 (by decide +kernel)
theorem bs7_1629 : CodeSupport 7 [12,5,3,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0644 (by decide +kernel)
theorem bs7_1630 : CodeSupport 7 [12,5,3,3,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0647 (by decide +kernel)
theorem bs7_1631 : CodeSupport 7 [12,5,3,3,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0648 (by decide +kernel)
theorem bs7_1632 : CodeSupport 7 [12,5,3,3,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0649 (by decide +kernel)
theorem bs7_1633 : CodeSupport 7 [12,5,3,3,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0650 (by decide +kernel)
theorem bs7_1634 : CodeSupport 7 [12,5,3,3,2,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1635 : CodeSupport 7 [12,5,3,3,2,2,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0651 (by decide +kernel)
theorem bs7_1636 : CodeSupport 7 [12,5,4,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0653 (by decide +kernel)
theorem bs7_1637 : CodeSupport 7 [12,5,4,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0654 (by decide +kernel)
theorem bs7_1638 : CodeSupport 7 [12,5,4,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0655 (by decide +kernel)
theorem bs7_1639 : CodeSupport 7 [12,5,4,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0656 (by decide +kernel)
theorem bs7_1640 : CodeSupport 7 [12,5,4,3,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0661 (by decide +kernel)
theorem bs7_1641 : CodeSupport 7 [12,5,4,3,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0662 (by decide +kernel)
theorem bs7_1642 : CodeSupport 7 [12,5,4,4,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1643 : CodeSupport 7 [12,5,4,4,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0664 (by decide +kernel)
theorem bs7_1644 : CodeSupport 7 [12,5,5,2,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1645 : CodeSupport 7 [12,5,5,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0668 (by decide +kernel)
theorem bs7_1646 : CodeSupport 7 [12,5,5,2,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1647 : CodeSupport 7 [12,5,5,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0669 (by decide +kernel)
theorem bs7_1648 : CodeSupport 7 [12,5,5,4,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1649 : CodeSupport 7 [12,5,5,4,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0671 (by decide +kernel)
theorem bs7_1650 : CodeSupport 7 [12,6,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0697 (by decide +kernel)
theorem bs7_1651 : CodeSupport 7 [12,6,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0698 (by decide +kernel)
theorem bs7_1652 : CodeSupport 7 [12,6,5,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1653 : CodeSupport 7 [12,6,5,3,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0728 (by decide +kernel)
theorem bs7_1654 : CodeSupport 7 [12,6,5,4,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1655 : CodeSupport 7 [12,6,5,4,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0729 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
