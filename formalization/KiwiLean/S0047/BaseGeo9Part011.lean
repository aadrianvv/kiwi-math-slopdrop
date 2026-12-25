import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1583 : Cover := (.fork 0 18 (.four [16,3,3,1,1,1,1,1,1]) (.four [17,3,2,1,1,1,1,1,1]))
theorem cbb9_1583 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) 0 16) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) 2 4) 1 8) bb9_1583=true := by decide +kernel
def bb9_1586 : Cover := (.fork 4 2 (.four [16,4,2,1,1,1,1,1,1]) (.four [16,3,3,1,1,1,1,1,1]))
theorem cbb9_1586 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) 0 16) 5 2) 6 2) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) 2 4) bb9_1586=true := by decide +kernel
def bb9_1589 : Cover := (.four [16,3,3,1,1,1,1,1,1])
theorem cbb9_1589 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) 0 16) 5 2) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) bb9_1589=true := by decide +kernel
def bb9_1593 : Cover := (.four [10,9,3,1,1,1,1,1,1])
theorem cbb9_1593 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 1 11) 0 15) bb9_1593=true := by decide +kernel
def bb9_1597 : Cover := (.fork 0 21 (.four [17,3,2,1,1,1,1,1,1]) (.four [19,2,1,1,1,1,1,1,1]))
theorem cbb9_1597 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 1 11) 2 4) 3 2) 1 10) bb9_1597=true := by decide +kernel
def bb9_1600 : Cover := (.fork 0 20 (.four [16,4,2,1,1,1,1,1,1]) (.four [19,2,1,1,1,1,1,1,1]))
theorem cbb9_1600 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 0 16) 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 1 11) 2 4) 3 2) bb9_1600=true := by decide +kernel
def bb9_1603 : Cover := (.four [16,3,3,1,1,1,1,1,1])
theorem cbb9_1603 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 0 16) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 1 11) 2 4) bb9_1603=true := by decide +kernel
def bb9_1604 : Cover := (.four [16,4,2,1,1,1,1,1,1])
theorem cbb9_1604 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 0 16) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 1 11) bb9_1604=true := by decide +kernel
def bb9_1610 : Cover := (.four [12,7,3,1,1,1,1,1,1])
theorem cbb9_1610 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 0 16) 2 3) 1 13) 1 12) bb9_1610=true := by decide +kernel
def bb9_1611 : Cover := (.fork 6 1 (.four [13,8,1,1,1,1,1,1,1]) (.fork 0 14 (.four [13,6,3,1,1,1,1,1,1]) (.four [15,5,2,1,1,1,1,1,1])))
theorem cbb9_1611 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 1 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 0 16) 2 3) 1 13) bb9_1611=true := by decide +kernel
def bb9_1616 : Cover := (.four [14,6,2,1,1,1,1,1,1])
theorem cbb9_1616 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 1 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 0 16) 2 3) bb9_1616=true := by decide +kernel
def bb9_1617 : Cover := (.four [12,7,3,1,1,1,1,1,1])
theorem cbb9_1617 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 0 16) bb9_1617=true := by decide +kernel
def bb9_1620 : Cover := (.fork 0 17 (.four [17,5,2,1,1,1,1]) (.fork 1 13 (.four [18,4,2,1,1,1,1]) (.four [18,5,1,1,1,1,1])))
theorem cbb9_1620 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 11 0) 0 18) bb9_1620=true := by decide +kernel
def bb9_1627 : Cover := (.fork 0 19 (.fork 1 14 (.four [19,3,2,1,1,1,1]) (.four [19,4,1,1,1,1,1])) (.four [20,3,1,1,1,1,1]))
theorem cbb9_1627 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) 0 19) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 11 0) 2 2) 0 20) bb9_1627=true := by decide +kernel
def bb9_1632 : Cover := (.four [21,2,1,1,1,1,1])
theorem cbb9_1632 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) 0 19) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 11 0) 2 2) bb9_1632=true := by decide +kernel
def bb9_1633 : Cover := (.four [19,4,1,1,1,1,1])
theorem cbb9_1633 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) 0 19) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 11 0) bb9_1633=true := by decide +kernel
def bb9_1635 : Cover := (.fork 1 13 (.fork 0 19 (.four [17,3,2,1,1,1,1,1,1]) (.four [20,1,1,1,1,1,1,1,1])) (.four [17,4,1,1,1,1,1,1,1]))
theorem cbb9_1635 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 2 2) bb9_1635=true := by decide +kernel
def bb9_1640 : Cover := (.four [17,3,2,1,1,1,1,1,1])
theorem cbb9_1640 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) 11 1) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) bb9_1640=true := by decide +kernel
def bb9_1641 : Cover := (.four [12,7,3,1,1,1,1,1,1])
theorem cbb9_1641 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) bb9_1641=true := by decide +kernel
def bb9_1642 : Cover := (.four [10,8,4,1,1,1,1,1,1])
theorem cbb9_1642 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 3 4) (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) bb9_1642=true := by decide +kernel
def bb9_1650 : Cover := (.fork 26 0 (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1650 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) 3 3) 4 1) bb9_1650=true := by decide +kernel
def bb9_1654 : Cover := (.fork 2 3 (.fork 3 2 (.four [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1654 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) 3 3) 2 4) bb9_1654=true := by decide +kernel
def bb9_1659 : Cover := (.fork 2 5 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1659 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 4 2) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) 3 3) bb9_1659=true := by decide +kernel
def bb9_1664 : Cover := (.fork 4 1 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1664 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) 2 5) 4 2) bb9_1664=true := by decide +kernel
def bb9_1667 : Cover := (.fork 3 4 (.four [8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1667 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 3 4) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) 2 5) bb9_1667=true := by decide +kernel
def bb9_1670 : Cover := (.fork 18 0 (.four [8,8,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1670 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 3 4) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) bb9_1670=true := by decide +kernel
def bb9_1675 : Cover := (.fork 24 0 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1675 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 3 3) 4 1) bb9_1675=true := by decide +kernel
def bb9_1679 : Cover := (.fork 2 3 (.fork 3 2 (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1679 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 3 3) 2 4) bb9_1679=true := by decide +kernel
def bb9_1684 : Cover := (.fork 2 5 (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1684 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) 4 2) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 3 3) bb9_1684=true := by decide +kernel
def bb9_1689 : Cover := (.fork 4 1 (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1689 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 2 5) 4 2) bb9_1689=true := by decide +kernel
def bb9_1692 : Cover := (.fork 3 4 (.four [10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,5,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1692 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) 3 4) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 2 5) bb9_1692=true := by decide +kernel
def bb9_1696 : Cover := (.fork 4 1 (.four [10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1696 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) 3 4) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 4 2) bb9_1696=true := by decide +kernel
def bb9_1699 : Cover := (.fork 1 8 (.fork 3 5 (.four [10,5,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,7,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,6,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1699 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) 3 4) 2 6) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) bb9_1699=true := by decide +kernel
def bb9_1706 : Cover := (.four [8,8,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1706 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 0 9) 17 0) bb9_1706=true := by decide +kernel
def bb9_1709 : Cover := (.fork 3 3 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1709 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 0 9) 2 7) 4 1) bb9_1709=true := by decide +kernel
def bb9_1712 : Cover := (.fork 0 8 (.fork 3 4 (.four [8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [9,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1712 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 17 1) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 0 9) 2 7) bb9_1712=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
