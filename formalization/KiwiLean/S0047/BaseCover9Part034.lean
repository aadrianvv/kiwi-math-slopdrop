import KiwiLean.S0047.BaseGeo9Part034
import KiwiLean.S0047.BaseSigned7_022
import KiwiLean.S0047.BaseSigned7_024
import KiwiLean.S0047.BaseSigned7_027
import KiwiLean.S0047.BaseSigned7_032
import KiwiLean.S0047.BaseSigned7_033
import KiwiLean.S0047.BaseSigned7_037
import KiwiLean.S0047.BaseSigned7_038
import KiwiLean.S0047.BaseSigned7_039
import KiwiLean.S0047.BaseSigned7_040
import KiwiLean.S0047.BaseSigned7_041
import KiwiLean.S0047.BaseSigned7_042
import KiwiLean.S0047.BaseSigned7_043
import KiwiLean.S0047.BaseSigned7_044
import KiwiLean.S0047.BaseSigned7_047
import KiwiLean.S0047.BaseSigned7_048
import KiwiLean.S0047.BaseSigned7_049
import KiwiLean.S0047.BaseSigned7_050
import KiwiLean.S0047.BaseSigned7_051
import KiwiLean.S0047.BaseSigned7_052
import KiwiLean.S0047.BaseSigned7_053
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_4787 : Supported 7 bb9_4787 := (fun | true=>bs7_1546 | false=>bs7_1547)
theorem sbb9_4790 : Supported 7 bb9_4790 := (fun | true=>bs7_1504 | false=>bs7_1505)
theorem sbb9_4794 : Supported 7 bb9_4794 := ⟨(fun | true=>bs7_0992 | false=>bs7_0993),(fun | true=>bs7_1366 | false=>bs7_1367)⟩
theorem sbb9_4797 : Supported 7 bb9_4797 := ⟨(fun | true=>bs7_1186 | false=>bs7_1187),(fun | true=>bs7_1572 | false=>bs7_1573)⟩
theorem sbb9_4800 : Supported 7 bb9_4800 := (fun | true=>bs7_1380 | false=>bs7_1381)
theorem sbb9_4803 : Supported 7 bb9_4803 := ⟨⟨(fun | true=>bs7_1186 | false=>bs7_1187),(fun | true=>bs7_1406 | false=>bs7_1407)⟩,(fun | true=>bs7_1366 | false=>bs7_1367)⟩
theorem sbb9_4808 : Supported 7 bb9_4808 := (fun | true=>bs7_1366 | false=>bs7_1367)
theorem sbb9_4809 : Supported 7 bb9_4809 := (fun | true=>bs7_1380 | false=>bs7_1381)
theorem sbb9_4813 : Supported 7 bb9_4813 := ⟨⟨(fun | true=>bs7_1366 | false=>bs7_1367),(fun | true=>bs7_1572 | false=>bs7_1573)⟩,(fun | true=>bs7_1712 | false=>bs7_1713)⟩
theorem sbb9_4818 : Supported 7 bb9_4818 := ⟨(fun | true=>bs7_1572 | false=>bs7_1573),(fun | true=>bs7_1828 | false=>bs7_1829)⟩
theorem sbb9_4821 : Supported 7 bb9_4821 := (fun | true=>bs7_1712 | false=>bs7_1713)
theorem sbb9_4822 : Supported 7 bb9_4822 := (fun | true=>bs7_1712 | false=>bs7_1713)
theorem sbb9_4829 : Supported 7 bb9_4829 := (fun | true=>bs7_1480 | false=>bs7_1481)
theorem sbb9_4830 : Supported 7 bb9_4830 := ⟨⟨(fun | true=>bs7_1396 | false=>bs7_1397),(fun | true=>bs7_0798 | false=>bs7_0799)⟩,(fun | true=>bs7_1218 | false=>bs7_1219)⟩
theorem sbb9_4835 : Supported 7 bb9_4835 := ⟨⟨(fun | true=>bs7_1524 | false=>bs7_1525),(fun | true=>bs7_1494 | false=>bs7_1495)⟩,(fun | true=>bs7_0866 | false=>bs7_0867)⟩
theorem sbb9_4840 : Supported 7 bb9_4840 := ⟨(fun | true=>bs7_1492 | false=>bs7_1493),⟨(fun | true=>bs7_1464 | false=>bs7_1465),(fun | true=>bs7_0824 | false=>bs7_0825)⟩⟩
theorem sbb9_4847 : Supported 7 bb9_4847 := ⟨(fun | true=>bs7_1770 | false=>bs7_1771),(fun | true=>bs7_1942 | false=>bs7_1943)⟩
theorem sbb9_4851 : Supported 7 bb9_4851 := ⟨⟨(fun | true=>bs7_1396 | false=>bs7_1397),(fun | true=>bs7_1596 | false=>bs7_1597)⟩,(fun | true=>bs7_1596 | false=>bs7_1597)⟩
theorem sbb9_4856 : Supported 7 bb9_4856 := (fun | true=>bs7_1614 | false=>bs7_1615)
theorem sbb9_4860 : Supported 7 bb9_4860 := ⟨(fun | true=>bs7_1732 | false=>bs7_1733),(fun | true=>bs7_1844 | false=>bs7_1845)⟩
theorem sbb9_4863 : Supported 7 bb9_4863 := ⟨(fun | true=>bs7_1844 | false=>bs7_1845),(fun | true=>bs7_1926 | false=>bs7_1927)⟩
theorem sbb9_4866 : Supported 7 bb9_4866 := (fun | true=>bs7_1926 | false=>bs7_1927)
theorem sbb9_4867 : Supported 7 bb9_4867 := (fun | true=>bs7_1746 | false=>bs7_1747)
theorem sbb9_4871 : Supported 7 bb9_4871 := ⟨(fun | true=>bs7_1552 | false=>bs7_1553),(fun | true=>bs7_1560 | false=>bs7_1561)⟩
theorem sbb9_4874 : Supported 7 bb9_4874 := ⟨(fun | true=>bs7_1542 | false=>bs7_1543),⟨(fun | true=>bs7_1558 | false=>bs7_1559),(fun | true=>bs7_1550 | false=>bs7_1551)⟩⟩
theorem sbb9_4879 : Supported 7 bb9_4879 := ⟨(fun | true=>bs7_1880 | false=>bs7_1881),(fun | true=>bs7_1876 | false=>bs7_1877)⟩
theorem sbb9_4884 : Supported 7 bb9_4884 := (fun | true=>bs7_1538 | false=>bs7_1539)
theorem sbb9_4886 : Supported 7 bb9_4886 := ⟨⟨(fun | true=>bs7_1218 | false=>bs7_1219),(fun | true=>bs7_1396 | false=>bs7_1397)⟩,(fun | true=>bs7_1596 | false=>bs7_1597)⟩
theorem sbb9_4891 : Supported 7 bb9_4891 := (fun | true=>bs7_1396 | false=>bs7_1397)
theorem sbb9_4895 : Supported 7 bb9_4895 := ⟨⟨(fun | true=>bs7_1418 | false=>bs7_1419),(fun | true=>bs7_1464 | false=>bs7_1465)⟩,(fun | true=>bs7_1426 | false=>bs7_1427)⟩
theorem sbb9_4900 : Supported 7 bb9_4900 := (fun | true=>bs7_1740 | false=>bs7_1741)
theorem sbb9_4901 : Supported 7 bb9_4901 := (fun | true=>bs7_1426 | false=>bs7_1427)
theorem sbb9_4902 : Supported 7 bb9_4902 := (fun | true=>bs7_1426 | false=>bs7_1427)
theorem sbb9_4908 : Supported 7 bb9_4908 := ⟨⟨(fun | true=>bs7_1396 | false=>bs7_1397),(fun | true=>bs7_1732 | false=>bs7_1733)⟩,(fun | true=>bs7_1926 | false=>bs7_1927)⟩
theorem sbb9_4913 : Supported 7 bb9_4913 := ⟨⟨(fun | true=>bs7_1418 | false=>bs7_1419),(fun | true=>bs7_1450 | false=>bs7_1451)⟩,(fun | true=>bs7_1854 | false=>bs7_1855)⟩
theorem sbb9_4921 : Supported 7 bb9_4921 := ⟨(fun | true=>bs7_1462 | false=>bs7_1463),(fun | true=>bs7_1468 | false=>bs7_1469)⟩

end
end KiwiLean.S0047.BaseCert
