import KiwiLean.S0047.BaseGeo8Join002
import KiwiLean.S0047.BaseGeo8Join005
import KiwiLean.S0047.BaseGeo8Join007
import KiwiLean.S0047.BaseGeo8Part010
import KiwiLean.S0047.BaseGeo8Part011
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_1377 : Cover := .fork 5 1 bb8_1378 bb8_1433
theorem cbb8_1377 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) (upperCut (fun _=>tri 8) 2 4) bb8_1377=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1378,cbb8_1433⟩
def bb8_1349 : Cover := .fork 12 0 bb8_1350 bb8_1377
theorem cbb8_1349 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) (upperCut (fun _=>tri 8) 2 4) bb8_1349=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1350,cbb8_1377⟩
def bb8_1481 : Cover := .fork 0 9 bb8_1482 bb8_1487
theorem cbb8_1481 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) 6 1) 5 1) bb8_1481=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1482,cbb8_1487⟩
def bb8_1492 : Cover := .fork 0 9 bb8_1493 bb8_1496
theorem cbb8_1492 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) 6 1) bb8_1492=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1493,cbb8_1496⟩
def bb8_1480 : Cover := .fork 5 1 bb8_1481 bb8_1492
theorem cbb8_1480 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) 6 1) bb8_1480=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1481,cbb8_1492⟩
def bb8_1499 : Cover := .fork 4 2 bb8_1500 bb8_1505
theorem cbb8_1499 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 6 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) bb8_1499=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1500,cbb8_1505⟩
def bb8_1479 : Cover := .fork 6 1 bb8_1480 bb8_1499
theorem cbb8_1479 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 0 10) bb8_1479=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1480,cbb8_1499⟩
def bb8_1507 : Cover := .fork 4 1 bb8_1508 bb8_1513
theorem cbb8_1507 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) 5 1) bb8_1507=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1508,cbb8_1513⟩
def bb8_1506 : Cover := .fork 5 1 bb8_1507 bb8_1518
theorem cbb8_1506 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 0 11) (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) bb8_1506=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1507,cbb8_1518⟩
def bb8_1478 : Cover := .fork 0 10 bb8_1479 bb8_1506
theorem cbb8_1478 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) (upperCut (upperCut (fun _=>tri 8) 1 6) 1 5) bb8_1478=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1479,cbb8_1506⟩
def bb8_1522 : Cover := .fork 2 5 bb8_1523 bb8_1526
theorem cbb8_1522 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 4 1) 0 11) bb8_1522=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1523,cbb8_1526⟩
def bb8_1529 : Cover := .fork 0 13 bb8_1530 bb8_1535
theorem cbb8_1529 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 4 1) bb8_1529=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1530,cbb8_1535⟩
def bb8_1521 : Cover := .fork 0 11 bb8_1522 bb8_1529
theorem cbb8_1521 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 4 1) bb8_1521=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1522,cbb8_1529⟩
def bb8_1538 : Cover := .fork 0 9 bb8_1539 bb8_1542
theorem cbb8_1538 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 0 10) 2 5) bb8_1538=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1539,cbb8_1542⟩
def bb8_1537 : Cover := .fork 2 5 bb8_1538 bb8_1545
theorem cbb8_1537 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 4 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) 0 10) bb8_1537=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1538,cbb8_1545⟩
def bb8_1536 : Cover := .fork 0 10 bb8_1537 bb8_1550
theorem cbb8_1536 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 4 2) (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) bb8_1536=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1537,cbb8_1550⟩
def bb8_1520 : Cover := .fork 4 1 bb8_1521 bb8_1536
theorem cbb8_1520 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) (upperCut (upperCut (fun _=>tri 8) 1 6) 5 1) bb8_1520=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1521,cbb8_1536⟩
def bb8_1553 : Cover := .fork 7 1 bb8_1554 bb8_1559
theorem cbb8_1553 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 5 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 1 6) 0 9) 3 3) bb8_1553=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1554,cbb8_1559⟩
def bb8_1552 : Cover := .fork 3 3 bb8_1553 bb8_1560
theorem cbb8_1552 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 5 2) (upperCut (upperCut (fun _=>tri 8) 1 6) 0 9) bb8_1552=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1553,cbb8_1560⟩
def bb8_1551 : Cover := .fork 0 9 bb8_1552 bb8_1561
theorem cbb8_1551 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) 5 2) (upperCut (fun _=>tri 8) 1 6) bb8_1551=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1552,cbb8_1561⟩
def bb8_1519 : Cover := .fork 5 1 bb8_1520 bb8_1551
theorem cbb8_1519 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 6) (upperCut (fun _=>tri 8) 1 6) bb8_1519=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1520,cbb8_1551⟩
def bb8_1477 : Cover := .fork 1 5 bb8_1478 bb8_1519
theorem cbb8_1477 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) (upperCut (fun _=>tri 8) 1 6) bb8_1477=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1478,cbb8_1519⟩
def bb8_1565 : Cover := .fork 4 1 bb8_1566 bb8_1571
theorem cbb8_1565 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 5) 1 7) 5 1) bb8_1565=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1566,cbb8_1571⟩
def bb8_1564 : Cover := .fork 5 1 bb8_1565 bb8_1576
theorem cbb8_1564 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) (upperCut (upperCut (fun _=>tri 8) 2 5) 1 7) bb8_1564=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1565,cbb8_1576⟩
def bb8_1580 : Cover := .fork 1 8 bb8_1581 bb8_1584
theorem cbb8_1580 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 5) 3 2) 0 10) 0 9) bb8_1580=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1581,cbb8_1584⟩
def bb8_1579 : Cover := .fork 0 9 bb8_1580 bb8_1587
theorem cbb8_1579 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 5) 3 2) 0 10) bb8_1579=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1580,cbb8_1587⟩
def bb8_1578 : Cover := .fork 0 10 bb8_1579 bb8_1592
theorem cbb8_1578 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 1 8) (upperCut (upperCut (fun _=>tri 8) 2 5) 3 2) bb8_1578=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1579,cbb8_1592⟩
def bb8_1577 : Cover := .fork 3 2 bb8_1578 bb8_1593
theorem cbb8_1577 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 1 8) (upperCut (fun _=>tri 8) 2 5) bb8_1577=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1578,cbb8_1593⟩
def bb8_1563 : Cover := .fork 1 7 bb8_1564 bb8_1577
theorem cbb8_1563 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) (upperCut (fun _=>tri 8) 2 5) bb8_1563=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1564,cbb8_1577⟩
def bb8_1597 : Cover := .fork 0 9 bb8_1598 bb8_1601
theorem cbb8_1597 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 4 1) 2 6) 0 10) bb8_1597=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1598,cbb8_1601⟩
def bb8_1596 : Cover := .fork 0 10 bb8_1597 bb8_1604
theorem cbb8_1596 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) (upperCut (upperCut (fun _=>tri 8) 4 1) 2 6) bb8_1596=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1597,cbb8_1604⟩
def bb8_1605 : Cover := .fork 3 1 bb8_1606 bb8_1611
theorem cbb8_1605 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) 2 7) (upperCut (fun _=>tri 8) 4 1) bb8_1605=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1606,cbb8_1611⟩
def bb8_1595 : Cover := .fork 2 6 bb8_1596 bb8_1605
theorem cbb8_1595 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) (upperCut (fun _=>tri 8) 4 1) bb8_1595=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1596,cbb8_1605⟩
def bb8_1594 : Cover := .fork 4 1 bb8_1595 bb8_1612
theorem cbb8_1594 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) (fun _=>tri 8) bb8_1594=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1595,cbb8_1612⟩
def bb8_1562 : Cover := .fork 2 5 bb8_1563 bb8_1594
theorem cbb8_1562 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) (fun _=>tri 8) bb8_1562=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1563,cbb8_1594⟩
def bb8_1476 : Cover := .fork 1 6 bb8_1477 bb8_1562
theorem cbb8_1476 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) (fun _=>tri 8) bb8_1476=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1477,cbb8_1562⟩
def bb8_1348 : Cover := .fork 2 4 bb8_1349 bb8_1476
theorem cbb8_1348 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) (fun _=>tri 8) bb8_1348=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1349,cbb8_1476⟩
def bb8_0974 : Cover := .fork 2 3 bb8_0975 bb8_1348
theorem cbb8_0974 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 9) (fun _=>tri 8) bb8_0974=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0975,cbb8_1348⟩
def bb8_0376 : Cover := .fork 0 8 bb8_0377 bb8_0974
theorem cbb8_0376 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (fun _=>tri 8) bb8_0376=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0377,cbb8_0974⟩
def bb8_0000 : Cover := .fork 10 0 bb8_0001 bb8_0376
theorem cbb8_0000 : checkTree 8 (fun _=>true) (fun _=>true) startLo (fun _=>tri 8) bb8_0000=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0001,cbb8_0376⟩

end
end KiwiLean.S0047.BaseCert
