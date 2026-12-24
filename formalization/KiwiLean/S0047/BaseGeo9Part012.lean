import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1718 : Cover := (.fork 3 3 (.fork 1 8 (.four [8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1718 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 17 1) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 0 9) 4 1) bb9_1718=true := by decide +kernel
def bb9_1723 : Cover := (.four [8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1723 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 17 1) 2 8) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 0 9) bb9_1723=true := by decide +kernel
def bb9_1725 : Cover := (.four [10,8,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1725 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 16 0) bb9_1725=true := by decide +kernel
def bb9_1727 : Cover := (.fork 3 3 (.fork 3 2 (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1727 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 0 10) 16 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 7) bb9_1727=true := by decide +kernel
def bb9_1732 : Cover := (.fork 3 2 (.fork 1 9 (.four [10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1732 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 0 10) 16 1) 2 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) bb9_1732=true := by decide +kernel
def bb9_1740 : Cover := (.four [11,5,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1740 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) 18 0) bb9_1740=true := by decide +kernel
def bb9_1744 : Cover := (.fork 2 2 (.four [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1744 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) 3 2) 0 11) 2 4) bb9_1744=true := by decide +kernel
def bb9_1747 : Cover := (.fork 2 6 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1747 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) 3 2) 0 11) bb9_1747=true := by decide +kernel
def bb9_1750 : Cover := (.fork 2 4 (.fork 2 2 (.four [6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1750 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) 3 2) bb9_1750=true := by decide +kernel
def bb9_1757 : Cover := (.fork 0 11 (.fork 2 5 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1757 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) 4 1) 3 3) bb9_1757=true := by decide +kernel
def bb9_1762 : Cover := (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1762 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) 3 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) 4 1) bb9_1762=true := by decide +kernel
def bb9_1763 : Cover := (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1763 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) 3 3) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) bb9_1763=true := by decide +kernel
def bb9_1765 : Cover := (.four [11,6,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1765 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 17 0) bb9_1765=true := by decide +kernel
def bb9_1768 : Cover := (.four [11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1768 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 3 2) 21 0) bb9_1768=true := by decide +kernel
def bb9_1770 : Cover := (.fork 0 11 (.fork 2 3 (.four [6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1770 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) 21 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 3 2) 3 1) bb9_1770=true := by decide +kernel
def bb9_1775 : Cover := (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1775 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) 21 1) 3 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 3 2) bb9_1775=true := by decide +kernel
def bb9_1778 : Cover := (.fork 0 11 (.fork 2 5 (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1778 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 4 1) 3 3) bb9_1778=true := by decide +kernel
def bb9_1783 : Cover := (.four [11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1783 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) 3 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 4 1) bb9_1783=true := by decide +kernel
def bb9_1784 : Cover := (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1784 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) 3 3) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) bb9_1784=true := by decide +kernel
def bb9_1787 : Cover := (.four [11,6,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1787 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) 17 0) bb9_1787=true := by decide +kernel
def bb9_1790 : Cover := (.four [11,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1790 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) 0 11) 20 0) bb9_1790=true := by decide +kernel
def bb9_1792 : Cover := (.fork 1 10 (.fork 2 3 (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1792 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 17 1) 20 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) 0 11) 3 1) bb9_1792=true := by decide +kernel
def bb9_1797 : Cover := (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1797 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 17 1) 20 1) 3 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) 0 11) bb9_1797=true := by decide +kernel
def bb9_1799 : Cover := (.fork 2 3 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1799 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 17 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) 3 1) bb9_1799=true := by decide +kernel
def bb9_1802 : Cover := (.fork 1 10 (.fork 2 4 (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [12,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1802 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 17 1) 0 12) 3 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) bb9_1802=true := by decide +kernel
def bb9_1810 : Cover := (.four [11,6,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1810 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) 3 3) 17 0) bb9_1810=true := by decide +kernel
def bb9_1812 : Cover := (.fork 1 10 (.fork 2 4 (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1812 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) 3 3) 3 2) bb9_1812=true := by decide +kernel
def bb9_1817 : Cover := (.four [11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1817 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 17 1) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) 3 3) bb9_1817=true := by decide +kernel
def bb9_1820 : Cover := (.fork 1 10 (.fork 2 6 (.four [11,4,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,7,1,1,1,1,1,1,1,1,1,1])) (.four [11,5,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1820 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) 4 2) 3 4) bb9_1820=true := by decide +kernel
def bb9_1825 : Cover := (.four [11,6,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1825 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 3 4) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) 4 2) bb9_1825=true := by decide +kernel
def bb9_1826 : Cover := (.four [11,5,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1826 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 3 4) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) bb9_1826=true := by decide +kernel
def bb9_1828 : Cover := (.four [12,7,1,1,1,1,1,1,1,1,1])
theorem cbb9_1828 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 15 0) bb9_1828=true := by decide +kernel
def bb9_1830 : Cover := (.fork 17 0 (.four [12,5,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1830 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 0 12) 15 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 10) bb9_1830=true := by decide +kernel
def bb9_1834 : Cover := (.fork 2 4 (.fork 2 3 (.four [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [12,3,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [12,4,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1834 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 0 12) 15 1) 1 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 11) bb9_1834=true := by decide +kernel
def bb9_1839 : Cover := (.four [12,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1839 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 0 12) 15 1) 1 11) 1 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) bb9_1839=true := by decide +kernel
def bb9_1847 : Cover := (.fork 2 2 (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1847 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 0 14) 0 13) 2 4) bb9_1847=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
