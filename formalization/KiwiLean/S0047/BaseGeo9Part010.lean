import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1440 : Cover := (.four [10,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1440 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) 0 11) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 4 2) bb9_1440=true := by decide +kernel
def bb9_1443 : Cover := (.fork 21 0 (.four [7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1443 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 0 9) 5 2) bb9_1443=true := by decide +kernel
def bb9_1446 : Cover := (.fork 20 0 (.four [7,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1446 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) 4 3) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 0 9) bb9_1446=true := by decide +kernel
def bb9_1449 : Cover := (.four [7,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1449 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) 4 3) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) bb9_1449=true := by decide +kernel
def bb9_1453 : Cover := (.kernel 2 [6,6,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [8,6,6,6,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1453 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 4 3) 1 6) bb9_1453=true := by decide +kernel
def bb9_1455 : Cover := (.fork 21 0 (.four [7,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 2 5 (.kernel 2 [7,7,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,7,5,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_1455 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 4 3) 0 7) bb9_1455=true := by decide +kernel
def bb9_1460 : Cover := (.fork 20 0 (.four [8,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 2 5 (.kernel 2 [8,7,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [8,7,5,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_1460 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 1 7) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 4 3) bb9_1460=true := by decide +kernel
def bb9_1468 : Cover := (.kernel 2 [6,6,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [8,7,5,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1468 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 2 5) 6 1) 3 4) bb9_1468=true := by decide +kernel
def bb9_1469 : Cover := (.fork 4 4 (.kernel 2 [6,6,5,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1] [8,7,5,5,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 5 2 (.kernel 2 [6,6,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [8,7,5,5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.kernel 2 [6,6,5,5,5,3,1,1,1,1,1,1,1,1,1,1,1,1] [8,7,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_1469 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 4 4) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 2 5) 6 1) bb9_1469=true := by decide +kernel
def bb9_1474 : Cover := (.kernel 2 [6,6,4,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1] [8,7,5,5,5,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1474 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 4 4) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 2 5) bb9_1474=true := by decide +kernel
def bb9_1476 : Cover := (.fork 19 0 (.four [6,6,4,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1476 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 4 4) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 5 2) bb9_1476=true := by decide +kernel
def bb9_1479 : Cover := (.fork 18 0 (.four [6,6,5,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1479 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 4 4) 2 6) 5 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) bb9_1479=true := by decide +kernel
def bb9_1488 : Cover := (.fork 5 1 (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1488 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) 0 9) 3 4) 4 3) 4 2) bb9_1488=true := by decide +kernel
def bb9_1491 : Cover := (.fork 5 2 (.four [7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1491 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) 0 9) 3 4) 4 3) bb9_1491=true := by decide +kernel
def bb9_1494 : Cover := (.fork 6 1 (.fork 5 2 (.four [9,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [7,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1494 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) 0 9) 3 4) bb9_1494=true := by decide +kernel
def bb9_1499 : Cover := (.fork 19 0 (.four [9,4,3,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1499 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) 0 9) bb9_1499=true := by decide +kernel
def bb9_1503 : Cover := (.four [9,4,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1503 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) 19 0) bb9_1503=true := by decide +kernel
def bb9_1505 : Cover := (.fork 2 5 (.fork 5 1 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1505 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 10) 19 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) 4 2) bb9_1505=true := by decide +kernel
def bb9_1510 : Cover := (.four [7,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1510 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 10) 19 1) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) bb9_1510=true := by decide +kernel
def bb9_1514 : Cover := (.fork 2 5 (.fork 5 1 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [9,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1514 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 4 2) 0 12) 0 11) bb9_1514=true := by decide +kernel
def bb9_1519 : Cover := (.fork 2 5 (.fork 5 1 (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1519 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 11) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 4 2) 0 12) bb9_1519=true := by decide +kernel
def bb9_1524 : Cover := (.four [9,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1524 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 11) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 4 2) bb9_1524=true := by decide +kernel
def bb9_1525 : Cover := (.four [6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1525 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 11) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) bb9_1525=true := by decide +kernel
def bb9_1531 : Cover := (.fork 2 6 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1531 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) 0 10) 0 9) 4 2) 4 1) bb9_1531=true := by decide +kernel
def bb9_1534 : Cover := (.fork 2 6 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1534 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) 0 10) 0 9) 4 2) bb9_1534=true := by decide +kernel
def bb9_1537 : Cover := (.fork 4 3 (.fork 3 4 (.four [9,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [9,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1537 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) 0 10) 0 9) bb9_1537=true := by decide +kernel
def bb9_1542 : Cover := (.fork 3 4 (.fork 2 5 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1542 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) 0 10) bb9_1542=true := by decide +kernel
def bb9_1548 : Cover := (.fork 2 5 (.fork 0 12 (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1548 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) 4 1) bb9_1548=true := by decide +kernel
def bb9_1553 : Cover := (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1553 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 0 11) 4 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) bb9_1553=true := by decide +kernel
def bb9_1556 : Cover := (.fork 6 1 (.fork 4 3 (.four [8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1556 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 9) 2 5) bb9_1556=true := by decide +kernel
def bb9_1561 : Cover := (.four [9,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1561 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 5 2) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 9) bb9_1561=true := by decide +kernel
def bb9_1562 : Cover := (.four [6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1562 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 5 2) 0 10) (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) bb9_1562=true := by decide +kernel
def bb9_1566 : Cover := (.fork 1 8 (.fork 4 4 (.four [8,8,4,3,1,1,1,1,1]) (.four [8,8,5,2,1,1,1,1,1])) (.four [9,9,4,1,1,1,1,1,1]))
theorem cbb9_1566 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) 0 12) bb9_1566=true := by decide +kernel
def bb9_1572 : Cover := (.fork 2 6 (.fork 1 8 (.four [13,5,4,1,1,1,1,1,1]) (.four [13,6,3,1,1,1,1,1,1])) (.four [13,6,3,1,1,1,1,1,1]))
theorem cbb9_1572 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) 0 15) bb9_1572=true := by decide +kernel
def bb9_1578 : Cover := (.four [16,5,1,1,1,1,1,1,1])
theorem cbb9_1578 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) 0 16) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) 5 1) bb9_1578=true := by decide +kernel
def bb9_1581 : Cover := (.four [16,5,1,1,1,1,1,1,1])
theorem cbb9_1581 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) 0 16) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) 2 4) 6 1) bb9_1581=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
