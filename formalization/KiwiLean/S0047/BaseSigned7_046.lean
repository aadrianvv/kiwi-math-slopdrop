import KiwiLean.S0047.BaseSigned6_020
import KiwiLean.S0047.BaseSigned6_021
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1656 : CodeSupport 7 [12,6,5,5] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1657 : CodeSupport 7 [12,6,5,5] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0730 (by decide +kernel)
theorem bs7_1658 : CodeSupport 7 [12,7,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0747 (by decide +kernel)
theorem bs7_1659 : CodeSupport 7 [12,7,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0748 (by decide +kernel)
theorem bs7_1660 : CodeSupport 7 [12,7,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0751 (by decide +kernel)
theorem bs7_1661 : CodeSupport 7 [12,7,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0752 (by decide +kernel)
theorem bs7_1662 : CodeSupport 7 [12,7,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0753 (by decide +kernel)
theorem bs7_1663 : CodeSupport 7 [12,7,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0754 (by decide +kernel)
theorem bs7_1664 : CodeSupport 7 [12,7,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0757 (by decide +kernel)
theorem bs7_1665 : CodeSupport 7 [12,7,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0758 (by decide +kernel)
theorem bs7_1666 : CodeSupport 7 [12,7,3,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0759 (by decide +kernel)
theorem bs7_1667 : CodeSupport 7 [12,7,3,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0760 (by decide +kernel)
theorem bs7_1668 : CodeSupport 7 [12,8,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0759 (by decide +kernel)
theorem bs7_1669 : CodeSupport 7 [12,8,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0760 (by decide +kernel)
theorem bs7_1670 : CodeSupport 7 [12,8,2,2,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1671 : CodeSupport 7 [12,8,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0762 (by decide +kernel)
theorem bs7_1672 : CodeSupport 7 [12,8,5,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1673 : CodeSupport 7 [12,8,5,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0778 (by decide +kernel)
theorem bs7_1674 : CodeSupport 7 [12,8,6,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1675 : CodeSupport 7 [12,8,6,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0782 (by decide +kernel)
theorem bs7_1676 : CodeSupport 7 [12,9,2,2,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1677 : CodeSupport 7 [12,9,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0769 (by decide +kernel)
theorem bs7_1678 : CodeSupport 7 [12,9,4,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1679 : CodeSupport 7 [12,9,4,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0778 (by decide +kernel)
theorem bs7_1680 : CodeSupport 7 [12,9,4,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1681 : CodeSupport 7 [12,9,4,2,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0779 (by decide +kernel)
theorem bs7_1682 : CodeSupport 7 [12,9,5,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1683 : CodeSupport 7 [12,9,5,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0782 (by decide +kernel)
theorem bs7_1684 : CodeSupport 7 [12,9,7] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1685 : CodeSupport 7 [12,9,7] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0786 (by decide +kernel)
theorem bs7_1686 : CodeSupport 7 [12,10,2,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1687 : CodeSupport 7 [12,10,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0775 (by decide +kernel)
theorem bs7_1688 : CodeSupport 7 [12,10,3,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1689 : CodeSupport 7 [12,10,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0778 (by decide +kernel)
theorem bs7_1690 : CodeSupport 7 [12,10,4,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1691 : CodeSupport 7 [12,10,4,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0782 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
