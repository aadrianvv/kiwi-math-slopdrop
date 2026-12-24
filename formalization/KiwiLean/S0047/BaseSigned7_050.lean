import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.BaseSigned6_022
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1800 : CodeSupport 7 [13,8,4,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1801 : CodeSupport 7 [13,8,4,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0808 (by decide +kernel)
theorem bs7_1802 : CodeSupport 7 [13,9,3,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1803 : CodeSupport 7 [13,9,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0808 (by decide +kernel)
theorem bs7_1804 : CodeSupport 7 [13,9,5,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1805 : CodeSupport 7 [13,9,5,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0813 (by decide +kernel)
theorem bs7_1806 : CodeSupport 7 [13,9,6] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1807 : CodeSupport 7 [13,9,6] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0813 (by decide +kernel)
theorem bs7_1808 : CodeSupport 7 [13,10,2,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1809 : CodeSupport 7 [13,10,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0808 (by decide +kernel)
theorem bs7_1810 : CodeSupport 7 [13,10,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1811 : CodeSupport 7 [13,10,3,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0811 (by decide +kernel)
theorem bs7_1812 : CodeSupport 7 [13,10,5] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1813 : CodeSupport 7 [13,10,5] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0813 (by decide +kernel)
theorem bs7_1814 : CodeSupport 7 [13,11,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1815 : CodeSupport 7 [13,11,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0811 (by decide +kernel)
theorem bs7_1816 : CodeSupport 7 [13,11,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1817 : CodeSupport 7 [13,11,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0813 (by decide +kernel)
theorem bs7_1818 : CodeSupport 7 [13,12,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1819 : CodeSupport 7 [13,12,2,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0813 (by decide +kernel)
theorem bs7_1820 : CodeSupport 7 [13,13,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1821 : CodeSupport 7 [13,13,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0813 (by decide +kernel)
theorem bs7_1822 : CodeSupport 7 [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0450 (by decide +kernel)
theorem bs7_1823 : CodeSupport 7 [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0451 (by decide +kernel)
theorem bs7_1824 : CodeSupport 7 [14,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0552 (by decide +kernel)
theorem bs7_1825 : CodeSupport 7 [14,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0553 (by decide +kernel)
theorem bs7_1826 : CodeSupport 7 [14,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0554 (by decide +kernel)
theorem bs7_1827 : CodeSupport 7 [14,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0555 (by decide +kernel)
theorem bs7_1828 : CodeSupport 7 [14,2,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0556 (by decide +kernel)
theorem bs7_1829 : CodeSupport 7 [14,2,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0557 (by decide +kernel)
theorem bs7_1830 : CodeSupport 7 [14,2,2,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0558 (by decide +kernel)
theorem bs7_1831 : CodeSupport 7 [14,2,2,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0559 (by decide +kernel)
theorem bs7_1832 : CodeSupport 7 [14,2,2,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0562 (by decide +kernel)
theorem bs7_1833 : CodeSupport 7 [14,2,2,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0563 (by decide +kernel)
theorem bs7_1834 : CodeSupport 7 [14,3,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0627 (by decide +kernel)
theorem bs7_1835 : CodeSupport 7 [14,3,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0628 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
