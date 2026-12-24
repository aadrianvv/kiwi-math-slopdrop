import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_1450 : Cover := (.fork 0 9 (.fork 5 2 (.four [6,2,2,2,2,1,1,1,1,1,1,1]) (.four [5,4,3,2,1,1,1,1,1,1,1])) (.four [7,3,2,2,1,1,1,1,1,1,1]))
theorem cbb8_1450 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 4 3) 3 4) (upperCut (upperCut (fun _=>tri 8) 2 4) 1 4) bb8_1450=true := by decide +kernel
def bb8_1458 : Cover := (.fork 3 2 (.fork 8 1 (.four [5,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,2,1,1,1,1])) (.four [4,2,2,2,2,2,1,1,1,1,1,1,1]))
theorem cbb8_1458 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 1 5) 0 9) 4 2) bb8_1458=true := by decide +kernel
def bb8_1463 : Cover := (.four [4,3,3,2,2,1,1,1,1,1,1,1])
theorem cbb8_1463 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 1 5) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 1 5) 0 9) bb8_1463=true := by decide +kernel
def bb8_1464 : Cover := (.fork 0 10 (.fork 4 2 (.four [4,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [7,3,2,2,1,1,1,1,1,1,1])) (.four [5,3,2,2,2,1,1,1,1,1,1,1]))
theorem cbb8_1464 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 1 5) 0 10) (upperCut (upperCut (fun _=>tri 8) 2 4) 1 5) bb8_1464=true := by decide +kernel
def bb8_1470 : Cover := (.fork 1 6 (.fork 4 2 (.four [4,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [7,3,2,2,1,1,1,1,1,1,1])) (.four [5,3,2,2,2,1,1,1,1,1,1,1]))
theorem cbb8_1470 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 1 5) 1 6) (upperCut (upperCut (fun _=>tri 8) 2 4) 0 9) bb8_1470=true := by decide +kernel
def bb8_1475 : Cover := (.four [5,3,2,2,2,1,1,1,1,1,1,1])
theorem cbb8_1475 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 1 5) 1 6) 0 10) (upperCut (fun _=>tri 8) 2 4) bb8_1475=true := by decide +kernel
def bb8_1482 : Cover := (.fork 3 3 (.four [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 3 4 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,2,1,1,1,1,1,1,1,1,1,1])))
theorem cbb8_1482 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) 6 1) 5 1) 0 9) bb8_1482=true := by decide +kernel
def bb8_1487 : Cover := (.fork 3 3 (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 3 4 (.four [10,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,2,1,1,1,1,1,1,1,1,1])))
theorem cbb8_1487 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) 6 1) 5 1) bb8_1487=true := by decide +kernel
def bb8_1493 : Cover := (.fork 13 0 (.four [9,5,1,1,1,1,1,1,1]) (.four [7,3,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1493 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) 6 1) 0 9) bb8_1493=true := by decide +kernel
def bb8_1496 : Cover := (.fork 12 0 (.four [10,5,1,1,1,1,1,1]) (.four [8,3,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1496 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 5 2) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) 6 1) bb8_1496=true := by decide +kernel
def bb8_1500 : Cover := (.fork 8 1 (.fork 0 9 (.four [7,2,2,2,1,1,1,1,1,1,1,1]) (.four [8,2,2,2,1,1,1,1,1,1,1])) (.four [5,3,2,2,2,2,2,1,1,1]))
theorem cbb8_1500 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) 4 2) bb8_1500=true := by decide +kernel
def bb8_1505 : Cover := (.four [5,3,3,2,2,2,1,1,1,1])
theorem cbb8_1505 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 6 2) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) bb8_1505=true := by decide +kernel
def bb8_1508 : Cover := (.fork 0 13 (.fork 3 2 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,1,1,1,1,1,1,1,1,1,1,1])) (.four [11,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1508 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 5 1) 4 1) bb8_1508=true := by decide +kernel
def bb8_1513 : Cover := (.fork 3 3 (.fork 0 12 (.four [10,1,1,1,1,1,1,1,1,1,1,1]) (.four [12,1,1,1,1,1,1,1,1,1])) (.four [11,2,1,1,1,1,1,1,1,1]))
theorem cbb8_1513 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 0 11) 4 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 5 1) bb8_1513=true := by decide +kernel
def bb8_1518 : Cover := (.four [5,3,2,2,2,2,1,1,1,1,1])
theorem cbb8_1518 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 0 11) 5 2) (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) bb8_1518=true := by decide +kernel
def bb8_1523 : Cover := (.fork 3 2 (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1523 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 4 1) 0 11) 2 5) bb8_1523=true := by decide +kernel
def bb8_1526 : Cover := (.fork 3 3 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,3,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1526 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 4 1) 0 11) bb8_1526=true := by decide +kernel
def bb8_1530 : Cover := (.fork 0 12 (.fork 2 5 (.four [10,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,1,1,1,1,1,1,1,1,1,1])) (.four [11,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1530 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 4 1) 0 13) bb8_1530=true := by decide +kernel
def bb8_1535 : Cover := (.four [12,1,1,1,1,1,1,1,1,1])
theorem cbb8_1535 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 0 12) 0 14) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 4 1) bb8_1535=true := by decide +kernel
def bb8_1539 : Cover := (.fork 3 4 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,4,1,1,1,1,1,1,1,1]))
theorem cbb8_1539 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 0 10) 2 5) 0 9) bb8_1539=true := by decide +kernel
def bb8_1542 : Cover := (.fork 4 2 (.four [10,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,3,1,1,1,1,1,1,1,1]))
theorem cbb8_1542 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 4 2) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 0 10) 2 5) bb8_1542=true := by decide +kernel
def bb8_1545 : Cover := (.fork 4 2 (.fork 0 9 (.four [9,2,1,1,1,1,1,1,1,1,1,1]) (.four [10,2,1,1,1,1,1,1,1,1,1])) (.four [9,4,1,1,1,1,1,1,1,1]))
theorem cbb8_1545 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 4 2) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 0 10) bb8_1545=true := by decide +kernel
def bb8_1550 : Cover := (.four [11,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1550 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 4 2) 0 11) (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) bb8_1550=true := by decide +kernel
def bb8_1554 : Cover := (.fork 2 5 (.fork 4 2 (.four [8,2,2,1,1,1,1,1,1,1,1,1]) (.four [8,3,3,1,1,1,1,1,1,1])) (.four [8,3,2,1,1,1,1,1,1,1,1]))
theorem cbb8_1554 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 0 9) 3 3) 7 1) bb8_1554=true := by decide +kernel
def bb8_1559 : Cover := (.four [5,3,2,2,2,2,2,1,1,1])
theorem cbb8_1559 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 5 2) 7 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 0 9) 3 3) bb8_1559=true := by decide +kernel
def bb8_1560 : Cover := (.four [7,3,2,2,2,1,1,1,1,1])
theorem cbb8_1560 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 5 2) 3 4) (upperCut (upperCut (fun _=>tri 8) 1 6) 0 9) bb8_1560=true := by decide +kernel
def bb8_1561 : Cover := (.four [5,3,2,2,2,2,1,1,1,1,1])
theorem cbb8_1561 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 5 2) 0 10) (upperCut (fun _=>tri 8) 1 6) bb8_1561=true := by decide +kernel
def bb8_1566 : Cover := (.fork 0 11 (.fork 3 2 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,2,1,1,1,1,1,1,1,1,1,1])) (.four [11,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1566 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 5) 1 7) 5 1) 4 1) bb8_1566=true := by decide +kernel
def bb8_1571 : Cover := (.fork 3 3 (.fork 0 10 (.four [9,2,1,1,1,1,1,1,1,1,1,1]) (.four [11,2,1,1,1,1,1,1,1,1])) (.four [9,4,1,1,1,1,1,1,1,1]))
theorem cbb8_1571 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 4 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 5) 1 7) 5 1) bb8_1571=true := by decide +kernel
def bb8_1576 : Cover := (.four [5,3,2,2,2,2,1,1,1,1,1])
theorem cbb8_1576 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 5 2) (upperCut (upperCut (fun _=>tri 8) 2 5) 1 7) bb8_1576=true := by decide +kernel
def bb8_1581 : Cover := (.fork 5 1 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,2,2,2,2,1,1,1,1,1]))
theorem cbb8_1581 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 5) 3 2) 0 10) 0 9) 1 8) bb8_1581=true := by decide +kernel
def bb8_1584 : Cover := (.fork 5 1 (.four [9,2,1,1,1,1,1,1,1,1,1,1]) (.four [9,3,2,2,1,1,1,1,1]))
theorem cbb8_1584 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 1 8) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 5) 3 2) 0 10) 0 9) bb8_1584=true := by decide +kernel
def bb8_1587 : Cover := (.fork 1 8 (.fork 5 1 (.four [10,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,2,2,2,1,1,1,1,1])) (.four [9,2,2,1,1,1,1,1,1,1,1]))
theorem cbb8_1587 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 1 8) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 5) 3 2) 0 10) bb8_1587=true := by decide +kernel
def bb8_1592 : Cover := (.four [9,2,2,1,1,1,1,1,1,1,1])
theorem cbb8_1592 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 1 8) 0 11) (upperCut (upperCut (fun _=>tri 8) 2 5) 3 2) bb8_1592=true := by decide +kernel
def bb8_1593 : Cover := (.four [7,3,2,2,1,1,1,1,1,1,1])
theorem cbb8_1593 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 1 8) 3 3) (upperCut (fun _=>tri 8) 2 5) bb8_1593=true := by decide +kernel
def bb8_1598 : Cover := (.fork 3 3 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,4,1,1,1,1,1,1,1,1]))
theorem cbb8_1598 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 4 1) 2 6) 0 10) 0 9) bb8_1598=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
