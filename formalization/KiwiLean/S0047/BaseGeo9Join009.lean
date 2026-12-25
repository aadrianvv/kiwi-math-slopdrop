import KiwiLean.S0047.BaseGeo9Join008
import KiwiLean.S0047.BaseGeo9Part011
import KiwiLean.S0047.BaseGeo9Part012
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1619 : Cover := .fork 0 18 bb9_1620 bb9_1625
theorem cbb9_1619 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) 11 0) bb9_1619=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1620,cbb9_1625⟩
def bb9_1634 : Cover := .fork 2 2 bb9_1635 bb9_1640
theorem cbb9_1634 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) 11 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) bb9_1634=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1635,cbb9_1640⟩
def bb9_1618 : Cover := .fork 11 0 bb9_1619 bb9_1634
theorem cbb9_1618 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) 0 17) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) bb9_1618=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1619,cbb9_1634⟩
def bb9_1606 : Cover := .fork 0 16 bb9_1607 bb9_1618
theorem cbb9_1606 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) 2 4) bb9_1606=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1607,cbb9_1618⟩
def bb9_1605 : Cover := .fork 2 4 bb9_1606 bb9_1641
theorem cbb9_1605 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) 1 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) bb9_1605=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1606,cbb9_1641⟩
def bb9_1591 : Cover := .fork 1 11 bb9_1592 bb9_1605
theorem cbb9_1591 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) 3 3) bb9_1591=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1592,cbb9_1605⟩
def bb9_1590 : Cover := .fork 3 3 bb9_1591 bb9_1642
theorem cbb9_1590 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 1 10) (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) bb9_1590=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1591,cbb9_1642⟩
def bb9_1564 : Cover := .fork 1 9 bb9_1565 bb9_1590
theorem cbb9_1564 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 8) (upperCut (upperCut (fun _=>tri 9) 7 1) 13 0) bb9_1564=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1565,cbb9_1590⟩
def bb9_1653 : Cover := .fork 2 4 bb9_1654 bb9_1659
theorem cbb9_1653 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) 3 3) bb9_1653=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1654,cbb9_1659⟩
def bb9_1649 : Cover := .fork 4 1 bb9_1650 bb9_1653
theorem cbb9_1649 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) 3 3) bb9_1649=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1650,cbb9_1653⟩
def bb9_1663 : Cover := .fork 4 2 bb9_1664 bb9_1667
theorem cbb9_1663 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) 2 5) bb9_1663=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1664,cbb9_1667⟩
def bb9_1662 : Cover := .fork 2 5 bb9_1663 bb9_1670
theorem cbb9_1662 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) bb9_1662=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1663,cbb9_1670⟩
def bb9_1648 : Cover := .fork 3 3 bb9_1649 bb9_1662
theorem cbb9_1648 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 0 9) bb9_1648=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1649,cbb9_1662⟩
def bb9_1678 : Cover := .fork 2 4 bb9_1679 bb9_1684
theorem cbb9_1678 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 3 3) bb9_1678=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1679,cbb9_1684⟩
def bb9_1674 : Cover := .fork 4 1 bb9_1675 bb9_1678
theorem cbb9_1674 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 3 3) bb9_1674=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1675,cbb9_1678⟩
def bb9_1688 : Cover := .fork 4 2 bb9_1689 bb9_1692
theorem cbb9_1688 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) 2 5) bb9_1688=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1689,cbb9_1692⟩
def bb9_1695 : Cover := .fork 4 2 bb9_1696 bb9_1699
theorem cbb9_1695 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) 3 4) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) bb9_1695=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1696,cbb9_1699⟩
def bb9_1687 : Cover := .fork 2 5 bb9_1688 bb9_1695
theorem cbb9_1687 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) bb9_1687=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1688,cbb9_1695⟩
def bb9_1673 : Cover := .fork 3 3 bb9_1674 bb9_1687
theorem cbb9_1673 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) bb9_1673=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1674,cbb9_1687⟩
def bb9_1647 : Cover := .fork 0 9 bb9_1648 bb9_1673
theorem cbb9_1647 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 2 6) bb9_1647=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1648,cbb9_1673⟩
def bb9_1708 : Cover := .fork 4 1 bb9_1709 bb9_1712
theorem cbb9_1708 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 0 9) 2 7) bb9_1708=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1709,cbb9_1712⟩
def bb9_1717 : Cover := .fork 4 1 bb9_1718 bb9_1723
theorem cbb9_1717 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 17 1) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 0 9) bb9_1717=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1718,cbb9_1723⟩
def bb9_1707 : Cover := .fork 2 7 bb9_1708 bb9_1717
theorem cbb9_1707 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 0 9) bb9_1707=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1708,cbb9_1717⟩
def bb9_1705 : Cover := .fork 17 0 bb9_1706 bb9_1707
theorem cbb9_1705 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) 0 9) bb9_1705=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1706,cbb9_1707⟩
def bb9_1726 : Cover := .fork 2 7 bb9_1727 bb9_1732
theorem cbb9_1726 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 0 10) 16 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) bb9_1726=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1727,cbb9_1732⟩
def bb9_1724 : Cover := .fork 16 0 bb9_1725 bb9_1726
theorem cbb9_1724 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) bb9_1724=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1725,cbb9_1726⟩
def bb9_1704 : Cover := .fork 0 9 bb9_1705 bb9_1724
theorem cbb9_1704 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 2 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) bb9_1704=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1705,cbb9_1724⟩
def bb9_1646 : Cover := .fork 2 6 bb9_1647 bb9_1704
theorem cbb9_1646 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 10) bb9_1646=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1647,cbb9_1704⟩
def bb9_1743 : Cover := .fork 2 4 bb9_1744 bb9_1747
theorem cbb9_1743 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) 3 2) 0 11) bb9_1743=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1744,cbb9_1747⟩
def bb9_1742 : Cover := .fork 0 11 bb9_1743 bb9_1750
theorem cbb9_1742 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) 3 2) bb9_1742=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1743,cbb9_1750⟩
def bb9_1756 : Cover := .fork 3 3 bb9_1757 bb9_1762
theorem cbb9_1756 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) 4 1) bb9_1756=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1757,cbb9_1762⟩
def bb9_1755 : Cover := .fork 4 1 bb9_1756 bb9_1763
theorem cbb9_1755 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) bb9_1755=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1756,cbb9_1763⟩
def bb9_1741 : Cover := .fork 3 2 bb9_1742 bb9_1755
theorem cbb9_1741 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 18 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) bb9_1741=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1742,cbb9_1755⟩
def bb9_1739 : Cover := .fork 18 0 bb9_1740 bb9_1741
theorem cbb9_1739 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 1 8) bb9_1739=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1740,cbb9_1741⟩
def bb9_1769 : Cover := .fork 3 1 bb9_1770 bb9_1775
theorem cbb9_1769 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) 21 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 3 2) bb9_1769=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1770,cbb9_1775⟩
def bb9_1767 : Cover := .fork 21 0 bb9_1768 bb9_1769
theorem cbb9_1767 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 3 2) bb9_1767=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1768,cbb9_1769⟩
def bb9_1777 : Cover := .fork 3 3 bb9_1778 bb9_1783
theorem cbb9_1777 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) 4 1) bb9_1777=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1778,cbb9_1783⟩
def bb9_1776 : Cover := .fork 4 1 bb9_1777 bb9_1784
theorem cbb9_1776 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) bb9_1776=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1777,cbb9_1784⟩
def bb9_1766 : Cover := .fork 3 2 bb9_1767 bb9_1776
theorem cbb9_1766 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) 17 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) bb9_1766=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1767,cbb9_1776⟩
def bb9_1764 : Cover := .fork 17 0 bb9_1765 bb9_1766
theorem cbb9_1764 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) bb9_1764=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1765,cbb9_1766⟩
def bb9_1738 : Cover := .fork 1 8 bb9_1739 bb9_1764
theorem cbb9_1738 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 1 9) bb9_1738=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1739,cbb9_1764⟩
def bb9_1791 : Cover := .fork 3 1 bb9_1792 bb9_1797
theorem cbb9_1791 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 17 1) 20 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) 0 11) bb9_1791=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1792,cbb9_1797⟩
def bb9_1789 : Cover := .fork 20 0 bb9_1790 bb9_1791
theorem cbb9_1789 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) 0 11) bb9_1789=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1790,cbb9_1791⟩
def bb9_1798 : Cover := .fork 3 1 bb9_1799 bb9_1802
theorem cbb9_1798 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 17 1) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) bb9_1798=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1799,cbb9_1802⟩
def bb9_1788 : Cover := .fork 0 11 bb9_1789 bb9_1798
theorem cbb9_1788 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 17 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) bb9_1788=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1789,cbb9_1798⟩

end
end KiwiLean.S0047.BaseCert
