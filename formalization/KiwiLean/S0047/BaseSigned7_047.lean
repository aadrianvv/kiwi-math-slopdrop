import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.BaseSigned6_009
import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_021
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1692 : CodeSupport 7 [12,10,5,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1693 : CodeSupport 7 [12,10,5,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0786 (by decide +kernel)
theorem bs7_1694 : CodeSupport 7 [12,11,2,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1695 : CodeSupport 7 [12,11,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0778 (by decide +kernel)
theorem bs7_1696 : CodeSupport 7 [12,11,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1697 : CodeSupport 7 [12,11,3,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0782 (by decide +kernel)
theorem bs7_1698 : CodeSupport 7 [12,11,4,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1699 : CodeSupport 7 [12,11,4,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0786 (by decide +kernel)
theorem bs7_1700 : CodeSupport 7 [12,12,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1701 : CodeSupport 7 [12,12,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0782 (by decide +kernel)
theorem bs7_1702 : CodeSupport 7 [12,12,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1703 : CodeSupport 7 [12,12,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0786 (by decide +kernel)
theorem bs7_1704 : CodeSupport 7 [12,12,4] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1705 : CodeSupport 7 [12,12,4] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0786 (by decide +kernel)
theorem bs7_1706 : CodeSupport 7 [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0357 (by decide +kernel)
theorem bs7_1707 : CodeSupport 7 [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0358 (by decide +kernel)
theorem bs7_1708 : CodeSupport 7 [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0450 (by decide +kernel)
theorem bs7_1709 : CodeSupport 7 [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0451 (by decide +kernel)
theorem bs7_1710 : CodeSupport 7 [13,2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0452 (by decide +kernel)
theorem bs7_1711 : CodeSupport 7 [13,2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0453 (by decide +kernel)
theorem bs7_1712 : CodeSupport 7 [13,2,2,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0454 (by decide +kernel)
theorem bs7_1713 : CodeSupport 7 [13,2,2,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0455 (by decide +kernel)
theorem bs7_1714 : CodeSupport 7 [13,2,2,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0456 (by decide +kernel)
theorem bs7_1715 : CodeSupport 7 [13,2,2,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0457 (by decide +kernel)
theorem bs7_1716 : CodeSupport 7 [13,2,2,2,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0458 (by decide +kernel)
theorem bs7_1717 : CodeSupport 7 [13,2,2,2,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0459 (by decide +kernel)
theorem bs7_1718 : CodeSupport 7 [13,2,2,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0460 (by decide +kernel)
theorem bs7_1719 : CodeSupport 7 [13,2,2,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0461 (by decide +kernel)
theorem bs7_1720 : CodeSupport 7 [13,2,2,2,2,2,2,2,1] true :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0182 | false=>bs5_0183) (by decide +kernel) true
theorem bs7_1721 : CodeSupport 7 [13,2,2,2,2,2,2,2,1] false :=
  fourCode (m:=5) (by decide) (by decide +kernel) (fun | true=>bs5_0182 | false=>bs5_0183) (by decide +kernel) false
theorem bs7_1722 : CodeSupport 7 [13,3,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0552 (by decide +kernel)
theorem bs7_1723 : CodeSupport 7 [13,3,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0553 (by decide +kernel)
theorem bs7_1724 : CodeSupport 7 [13,3,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0554 (by decide +kernel)
theorem bs7_1725 : CodeSupport 7 [13,3,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0555 (by decide +kernel)
theorem bs7_1726 : CodeSupport 7 [13,3,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0556 (by decide +kernel)
theorem bs7_1727 : CodeSupport 7 [13,3,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0557 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
