import KiwiLean.S0047.BaseGeo9Join003
import KiwiLean.S0047.BaseGeo9Join006
import KiwiLean.S0047.BaseGeo9Join007
import KiwiLean.S0047.BaseGeo9Part010
import KiwiLean.S0047.BaseGeo9Part011
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1454 : Cover := .fork 0 7 bb9_1455 bb9_1460
theorem cbb9_1454 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 4 3) bb9_1454=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1455,cbb9_1460⟩
def bb9_1452 : Cover := .fork 1 6 bb9_1453 bb9_1454
theorem cbb9_1452 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 4 3) bb9_1452=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1453,cbb9_1454⟩
def bb9_1467 : Cover := .fork 3 4 bb9_1468 bb9_1469
theorem cbb9_1467 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 2 5) 6 1) bb9_1467=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1468,cbb9_1469⟩
def bb9_1466 : Cover := .fork 6 1 bb9_1467 bb9_1474
theorem cbb9_1466 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) 2 5) bb9_1466=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1467,cbb9_1474⟩
def bb9_1475 : Cover := .fork 5 2 bb9_1476 bb9_1479
theorem cbb9_1475 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 4 4) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) bb9_1475=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1476,cbb9_1479⟩
def bb9_1465 : Cover := .fork 2 5 bb9_1466 bb9_1475
theorem cbb9_1465 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) bb9_1465=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1466,cbb9_1475⟩
def bb9_1451 : Cover := .fork 4 3 bb9_1452 bb9_1465
theorem cbb9_1451 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 8) bb9_1451=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1452,cbb9_1465⟩
def bb9_1487 : Cover := .fork 4 2 bb9_1488 bb9_1491
theorem cbb9_1487 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) 0 9) 3 4) 4 3) bb9_1487=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1488,cbb9_1491⟩
def bb9_1486 : Cover := .fork 4 3 bb9_1487 bb9_1494
theorem cbb9_1486 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) 0 9) 3 4) bb9_1486=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1487,cbb9_1494⟩
def bb9_1485 : Cover := .fork 3 4 bb9_1486 bb9_1499
theorem cbb9_1485 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) 0 9) bb9_1485=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1486,cbb9_1499⟩
def bb9_1504 : Cover := .fork 4 2 bb9_1505 bb9_1510
theorem cbb9_1504 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 10) 19 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) bb9_1504=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1505,cbb9_1510⟩
def bb9_1502 : Cover := .fork 19 0 bb9_1503 bb9_1504
theorem cbb9_1502 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) bb9_1502=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1503,cbb9_1504⟩
def bb9_1484 : Cover := .fork 0 9 bb9_1485 bb9_1502
theorem cbb9_1484 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 0 10) bb9_1484=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1485,cbb9_1502⟩
def bb9_1513 : Cover := .fork 0 11 bb9_1514 bb9_1519
theorem cbb9_1513 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 4 2) 0 12) bb9_1513=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1514,cbb9_1519⟩
def bb9_1512 : Cover := .fork 0 12 bb9_1513 bb9_1524
theorem cbb9_1512 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) 4 2) bb9_1512=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1513,cbb9_1524⟩
def bb9_1511 : Cover := .fork 4 2 bb9_1512 bb9_1525
theorem cbb9_1511 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) bb9_1511=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1512,cbb9_1525⟩
def bb9_1483 : Cover := .fork 0 10 bb9_1484 bb9_1511
theorem cbb9_1483 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 6) bb9_1483=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1484,cbb9_1511⟩
def bb9_1530 : Cover := .fork 4 1 bb9_1531 bb9_1534
theorem cbb9_1530 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) 0 10) 0 9) 4 2) bb9_1530=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1531,cbb9_1534⟩
def bb9_1529 : Cover := .fork 4 2 bb9_1530 bb9_1537
theorem cbb9_1529 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) 0 10) 0 9) bb9_1529=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1530,cbb9_1537⟩
def bb9_1528 : Cover := .fork 0 9 bb9_1529 bb9_1542
theorem cbb9_1528 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) 0 10) bb9_1528=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1529,cbb9_1542⟩
def bb9_1547 : Cover := .fork 4 1 bb9_1548 bb9_1553
theorem cbb9_1547 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) bb9_1547=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1548,cbb9_1553⟩
def bb9_1527 : Cover := .fork 0 10 bb9_1528 bb9_1547
theorem cbb9_1527 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 5 1) bb9_1527=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1528,cbb9_1547⟩
def bb9_1555 : Cover := .fork 2 5 bb9_1556 bb9_1561
theorem cbb9_1555 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 5 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 0 9) bb9_1555=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1556,cbb9_1561⟩
def bb9_1554 : Cover := .fork 0 9 bb9_1555 bb9_1562
theorem cbb9_1554 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) 5 2) (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) bb9_1554=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1555,cbb9_1562⟩
def bb9_1526 : Cover := .fork 5 1 bb9_1527 bb9_1554
theorem cbb9_1526 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) 1 7) (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) bb9_1526=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1527,cbb9_1554⟩
def bb9_1482 : Cover := .fork 1 6 bb9_1483 bb9_1526
theorem cbb9_1482 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) 0 9) (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) bb9_1482=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1483,cbb9_1526⟩
def bb9_1450 : Cover := .fork 0 8 bb9_1451 bb9_1482
theorem cbb9_1450 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 3 4) (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) bb9_1450=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1451,cbb9_1482⟩
def bb9_1164 : Cover := .fork 3 3 bb9_1165 bb9_1450
theorem cbb9_1164 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) bb9_1164=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1165,cbb9_1450⟩
def bb9_0704 : Cover := .fork 1 5 bb9_0705 bb9_1164
theorem cbb9_0704 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 17 1) (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) bb9_0704=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0705,cbb9_1164⟩
def bb9_0424 : Cover := .fork 17 0 bb9_0425 bb9_0704
theorem cbb9_0424 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) bb9_0424=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0425,cbb9_0704⟩
def bb9_1582 : Cover := .fork 1 8 bb9_1583 bb9_1586
theorem cbb9_1582 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) 0 16) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) 2 4) bb9_1582=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1583,cbb9_1586⟩
def bb9_1580 : Cover := .fork 6 1 bb9_1581 bb9_1582
theorem cbb9_1580 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) 0 16) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) 2 4) bb9_1580=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1581,cbb9_1582⟩
def bb9_1579 : Cover := .fork 2 4 bb9_1580 bb9_1589
theorem cbb9_1579 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) 0 16) 5 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) bb9_1579=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1580,cbb9_1589⟩
def bb9_1577 : Cover := .fork 5 1 bb9_1578 bb9_1579
theorem cbb9_1577 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) 0 16) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) bb9_1577=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1578,cbb9_1579⟩
def bb9_1571 : Cover := .fork 0 15 bb9_1572 bb9_1577
theorem cbb9_1571 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 0 13) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) bb9_1571=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1572,cbb9_1577⟩
def bb9_1565 : Cover := .fork 0 12 bb9_1566 bb9_1571
theorem cbb9_1565 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 1 9) bb9_1565=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1566,cbb9_1571⟩
def bb9_1596 : Cover := .fork 1 10 bb9_1597 bb9_1600
theorem cbb9_1596 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 1 11) 2 4) 3 2) bb9_1596=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1597,cbb9_1600⟩
def bb9_1595 : Cover := .fork 3 2 bb9_1596 bb9_1603
theorem cbb9_1595 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 1 11) 2 4) bb9_1595=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1596,cbb9_1603⟩
def bb9_1594 : Cover := .fork 2 4 bb9_1595 bb9_1604
theorem cbb9_1594 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 0 16) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 1 11) bb9_1594=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1595,cbb9_1604⟩
def bb9_1592 : Cover := .fork 0 15 bb9_1593 bb9_1594
theorem cbb9_1592 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 1 11) bb9_1592=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1593,cbb9_1594⟩
def bb9_1609 : Cover := .fork 1 12 bb9_1610 bb9_1611
theorem cbb9_1609 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 0 16) 2 3) 1 13) bb9_1609=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1610,cbb9_1611⟩
def bb9_1608 : Cover := .fork 1 13 bb9_1609 bb9_1616
theorem cbb9_1608 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 0 16) 2 3) bb9_1608=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1609,cbb9_1616⟩
def bb9_1607 : Cover := .fork 2 3 bb9_1608 bb9_1617
theorem cbb9_1607 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 0 16) bb9_1607=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1608,cbb9_1617⟩
def bb9_1626 : Cover := .fork 0 20 bb9_1627 bb9_1632
theorem cbb9_1626 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) 0 19) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 11 0) 2 2) bb9_1626=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1627,cbb9_1632⟩
def bb9_1625 : Cover := .fork 2 2 bb9_1626 bb9_1633
theorem cbb9_1625 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) 0 19) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 11 0) bb9_1625=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1626,cbb9_1633⟩

end
end KiwiLean.S0047.BaseCert
