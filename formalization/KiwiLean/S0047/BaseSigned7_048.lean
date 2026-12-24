import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.BaseSigned6_018
import KiwiLean.S0047.BaseSigned6_019
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1728 : CodeSupport 7 [13,3,2,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0562 (by decide +kernel)
theorem bs7_1729 : CodeSupport 7 [13,3,2,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0563 (by decide +kernel)
theorem bs7_1730 : CodeSupport 7 [13,3,2,2,2,2,2,2] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0198 | false=>bs5_0199) (by decide +kernel) true
theorem bs7_1731 : CodeSupport 7 [13,3,2,2,2,2,2,2] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0198 | false=>bs5_0199) (by decide +kernel) false
theorem bs7_1732 : CodeSupport 7 [13,3,3,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0572 (by decide +kernel)
theorem bs7_1733 : CodeSupport 7 [13,3,3,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0573 (by decide +kernel)
theorem bs7_1734 : CodeSupport 7 [13,4,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0627 (by decide +kernel)
theorem bs7_1735 : CodeSupport 7 [13,4,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0628 (by decide +kernel)
theorem bs7_1736 : CodeSupport 7 [13,4,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0629 (by decide +kernel)
theorem bs7_1737 : CodeSupport 7 [13,4,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0630 (by decide +kernel)
theorem bs7_1738 : CodeSupport 7 [13,4,2,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0633 (by decide +kernel)
theorem bs7_1739 : CodeSupport 7 [13,4,2,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0634 (by decide +kernel)
theorem bs7_1740 : CodeSupport 7 [13,4,3,3,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0647 (by decide +kernel)
theorem bs7_1741 : CodeSupport 7 [13,4,3,3,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0648 (by decide +kernel)
theorem bs7_1742 : CodeSupport 7 [13,4,3,3,3,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1743 : CodeSupport 7 [13,4,3,3,3,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0652 (by decide +kernel)
theorem bs7_1744 : CodeSupport 7 [13,4,4,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0653 (by decide +kernel)
theorem bs7_1745 : CodeSupport 7 [13,4,4,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0654 (by decide +kernel)
theorem bs7_1746 : CodeSupport 7 [13,4,4,3,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0661 (by decide +kernel)
theorem bs7_1747 : CodeSupport 7 [13,4,4,3,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0662 (by decide +kernel)
theorem bs7_1748 : CodeSupport 7 [13,4,4,4,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1749 : CodeSupport 7 [13,4,4,4,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0664 (by decide +kernel)
theorem bs7_1750 : CodeSupport 7 [13,5,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0691 (by decide +kernel)
theorem bs7_1751 : CodeSupport 7 [13,5,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0692 (by decide +kernel)
theorem bs7_1752 : CodeSupport 7 [13,5,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0693 (by decide +kernel)
theorem bs7_1753 : CodeSupport 7 [13,5,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0694 (by decide +kernel)
theorem bs7_1754 : CodeSupport 7 [13,5,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0697 (by decide +kernel)
theorem bs7_1755 : CodeSupport 7 [13,5,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0698 (by decide +kernel)
theorem bs7_1756 : CodeSupport 7 [13,5,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0699 (by decide +kernel)
theorem bs7_1757 : CodeSupport 7 [13,5,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0700 (by decide +kernel)
theorem bs7_1758 : CodeSupport 7 [13,5,3,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0703 (by decide +kernel)
theorem bs7_1759 : CodeSupport 7 [13,5,3,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0704 (by decide +kernel)
theorem bs7_1760 : CodeSupport 7 [13,5,3,3,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0711 (by decide +kernel)
theorem bs7_1761 : CodeSupport 7 [13,5,3,3,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0712 (by decide +kernel)
theorem bs7_1762 : CodeSupport 7 [13,5,4,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0714 (by decide +kernel)
theorem bs7_1763 : CodeSupport 7 [13,5,4,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0715 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
