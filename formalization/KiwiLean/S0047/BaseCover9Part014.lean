import KiwiLean.S0047.BaseGeo9Part014
import KiwiLean.S0047.BaseSigned7_005
import KiwiLean.S0047.BaseSigned7_011
import KiwiLean.S0047.BaseSigned7_015
import KiwiLean.S0047.BaseSigned7_021
import KiwiLean.S0047.BaseSigned7_028
import KiwiLean.S0047.BaseSigned7_032
import KiwiLean.S0047.BaseSigned7_033
import KiwiLean.S0047.BaseSigned7_034
import KiwiLean.S0047.BaseSigned7_035
import KiwiLean.S0047.BaseSigned7_037
import KiwiLean.S0047.BaseSigned7_038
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
theorem sbb9_1997 : Supported 7 bb9_1997 := ⟨⟨(fun | true=>bs7_1708 | false=>bs7_1709),(fun | true=>bs7_1734 | false=>bs7_1735)⟩,(fun | true=>bs7_1824 | false=>bs7_1825)⟩
theorem sbb9_2002 : Supported 7 bb9_2002 := (fun | true=>bs7_1722 | false=>bs7_1723)
theorem sbb9_2003 : Supported 7 bb9_2003 := (fun | true=>bs7_1734 | false=>bs7_1735)
theorem sbb9_2008 : Supported 7 bb9_2008 := ⟨⟨(fun | true=>bs7_1360 | false=>bs7_1361),(fun | true=>bs7_1706 | false=>bs7_1707)⟩,(fun | true=>bs7_1906 | false=>bs7_1907)⟩
theorem sbb9_2013 : Supported 7 bb9_2013 := ⟨⟨(fun | true=>bs7_1566 | false=>bs7_1567),(fun | true=>bs7_1822 | false=>bs7_1823)⟩,(fun | true=>bs7_1906 | false=>bs7_1907)⟩
theorem sbb9_2020 : Supported 7 bb9_2020 := ⟨(fun | true=>bs7_1706 | false=>bs7_1707),(fun | true=>bs7_1822 | false=>bs7_1823)⟩
theorem sbb9_2023 : Supported 7 bb9_2023 := ⟨(fun | true=>bs7_1822 | false=>bs7_1823),(fun | true=>bs7_1906 | false=>bs7_1907)⟩
theorem sbb9_2026 : Supported 7 bb9_2026 := (fun | true=>bs7_1906 | false=>bs7_1907)
theorem sbb9_2027 : Supported 7 bb9_2027 := ⟨⟨(fun | true=>bs7_1928 | false=>bs7_1929),(fun | true=>bs7_1706 | false=>bs7_1707)⟩,(fun | true=>bs7_1906 | false=>bs7_1907)⟩
theorem sbb9_2034 : Supported 7 bb9_2034 := ⟨⟨(fun | true=>bs7_1822 | false=>bs7_1823),(fun | true=>bs7_1908 | false=>bs7_1909)⟩,(fun | true=>bs7_1908 | false=>bs7_1909)⟩
theorem sbb9_2039 : Supported 7 bb9_2039 := (fun | true=>bs7_1906 | false=>bs7_1907)
theorem sbb9_2040 : Supported 7 bb9_2040 := (fun | true=>bs7_1906 | false=>bs7_1907)
theorem sbb9_2048 : Supported 7 bb9_2048 := (fun | true=>bs7_1040 | false=>bs7_1041)
theorem sbb9_2049 : Supported 7 bb9_2049 := ⟨(fun | true=>bs7_1200 | false=>bs7_1201),⟨(fun | true=>bs7_1200 | false=>bs7_1201),(fun | true=>bs7_1270 | false=>bs7_1271)⟩⟩
theorem sbb9_2054 : Supported 7 bb9_2054 := ⟨⟨(fun | true=>bs7_0780 | false=>bs7_0781),(fun | true=>bs7_0210 | false=>bs7_0211)⟩,(fun | true=>bs7_0542 | false=>bs7_0543)⟩
theorem sbb9_2060 : Supported 7 bb9_2060 := ⟨(fun | true=>bs7_1604 | false=>bs7_1605),(fun | true=>bs7_0780 | false=>bs7_0781)⟩
theorem sbb9_2065 : Supported 7 bb9_2065 := ⟨(fun | true=>bs7_1182 | false=>bs7_1183),(fun | true=>bs7_1376 | false=>bs7_1377)⟩
theorem sbb9_2068 : Supported 7 bb9_2068 := ⟨(fun | true=>bs7_1568 | false=>bs7_1569),(fun | true=>bs7_1722 | false=>bs7_1723)⟩
theorem sbb9_2071 : Supported 7 bb9_2071 := ⟨(fun | true=>bs7_1774 | false=>bs7_1775),(fun | true=>bs7_1708 | false=>bs7_1709)⟩
theorem sbb9_2076 : Supported 7 bb9_2076 := ⟨⟨(fun | true=>bs7_1362 | false=>bs7_1363),(fun | true=>bs7_1568 | false=>bs7_1569)⟩,(fun | true=>bs7_1824 | false=>bs7_1825)⟩
theorem sbb9_2082 : Supported 7 bb9_2082 := ⟨⟨(fun | true=>bs7_1708 | false=>bs7_1709),(fun | true=>bs7_1824 | false=>bs7_1825)⟩,(fun | true=>bs7_1908 | false=>bs7_1909)⟩
theorem sbb9_2087 : Supported 7 bb9_2087 := (fun | true=>bs7_1824 | false=>bs7_1825)
theorem sbb9_2090 : Supported 7 bb9_2090 := ⟨⟨(fun | true=>bs7_1708 | false=>bs7_1709),(fun | true=>bs7_1846 | false=>bs7_1847)⟩,(fun | true=>bs7_1824 | false=>bs7_1825)⟩
theorem sbb9_2095 : Supported 7 bb9_2095 := (fun | true=>bs7_1908 | false=>bs7_1909)
theorem sbb9_2096 : Supported 7 bb9_2096 := (fun | true=>bs7_1722 | false=>bs7_1723)
theorem sbb9_2101 : Supported 7 bb9_2101 := (fun | true=>bs7_1202 | false=>bs7_1203)
theorem sbb9_2102 : Supported 7 bb9_2102 := ⟨(fun | true=>bs7_1202 | false=>bs7_1203),⟨(fun | true=>bs7_1364 | false=>bs7_1365),(fun | true=>bs7_1570 | false=>bs7_1571)⟩⟩
theorem sbb9_2107 : Supported 7 bb9_2107 := ⟨⟨(fun | true=>bs7_0764 | false=>bs7_0765),(fun | true=>bs7_0212 | false=>bs7_0213)⟩,(fun | true=>bs7_0544 | false=>bs7_0545)⟩
theorem sbb9_2113 : Supported 7 bb9_2113 := ⟨(fun | true=>bs7_1246 | false=>bs7_1247),(fun | true=>bs7_0404 | false=>bs7_0405)⟩
theorem sbb9_2116 : Supported 7 bb9_2116 := ⟨(fun | true=>bs7_1282 | false=>bs7_1283),(fun | true=>bs7_0574 | false=>bs7_0575)⟩
theorem sbb9_2121 : Supported 7 bb9_2121 := ⟨⟨(fun | true=>bs7_1184 | false=>bs7_1185),(fun | true=>bs7_1364 | false=>bs7_1365)⟩,(fun | true=>bs7_1710 | false=>bs7_1711)⟩
theorem sbb9_2127 : Supported 7 bb9_2127 := ⟨⟨(fun | true=>bs7_1570 | false=>bs7_1571),(fun | true=>bs7_1724 | false=>bs7_1725)⟩,(fun | true=>bs7_1710 | false=>bs7_1711)⟩
theorem sbb9_2132 : Supported 7 bb9_2132 := (fun | true=>bs7_1826 | false=>bs7_1827)
theorem sbb9_2135 : Supported 7 bb9_2135 := ⟨⟨(fun | true=>bs7_1570 | false=>bs7_1571),(fun | true=>bs7_1736 | false=>bs7_1737)⟩,(fun | true=>bs7_1710 | false=>bs7_1711)⟩
theorem sbb9_2140 : Supported 7 bb9_2140 := (fun | true=>bs7_1826 | false=>bs7_1827)
theorem sbb9_2141 : Supported 7 bb9_2141 := (fun | true=>bs7_1390 | false=>bs7_1391)

end
end KiwiLean.S0047.BaseCert
