import KiwiLean.S0047.BaseGeo9Part001
import KiwiLean.S0047.BaseSigned7_015
import KiwiLean.S0047.BaseSigned7_019
import KiwiLean.S0047.BaseSigned7_021
import KiwiLean.S0047.BaseSigned7_024
import KiwiLean.S0047.BaseSigned7_026
import KiwiLean.S0047.BaseSigned7_027
import KiwiLean.S0047.BaseSigned7_031
import KiwiLean.S0047.BaseSigned7_032
import KiwiLean.S0047.BaseSigned7_036
import KiwiLean.S0047.BaseSigned7_037
import KiwiLean.S0047.BaseSigned7_041
import KiwiLean.S0047.BaseSigned7_042
import KiwiLean.S0047.BaseSigned7_043
import KiwiLean.S0047.BaseSigned7_045
import KiwiLean.S0047.BaseSigned7_046
import KiwiLean.S0047.BaseSigned7_047
import KiwiLean.S0047.BaseSigned7_049
import KiwiLean.S0047.BaseSigned7_050
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_0132 : Supported 7 bb9_0132 := (fun | true=>bs7_1704 | false=>bs7_1705)
theorem sbb9_0133 : Supported 7 bb9_0133 := ⟨(fun | true=>bs7_1498 | false=>bs7_1499),(fun | true=>bs7_1124 | false=>bs7_1125)⟩
theorem sbb9_0141 : Supported 7 bb9_0141 := ⟨(fun | true=>bs7_0944 | false=>bs7_0945),(fun | true=>bs7_0898 | false=>bs7_0899)⟩
theorem sbb9_0144 : Supported 7 bb9_0144 := ⟨⟨(fun | true=>bs7_0702 | false=>bs7_0703),(fun | true=>bs7_0540 | false=>bs7_0541)⟩,(fun | true=>bs7_1316 | false=>bs7_1317)⟩
theorem sbb9_0149 : Supported 7 bb9_0149 := ⟨(fun | true=>bs7_1496 | false=>bs7_1497),(fun | true=>bs7_1494 | false=>bs7_1495)⟩
theorem sbb9_0155 : Supported 7 bb9_0155 := ⟨(fun | true=>bs7_1168 | false=>bs7_1169),(fun | true=>bs7_0948 | false=>bs7_0949)⟩
theorem sbb9_0160 : Supported 7 bb9_0160 := ⟨(fun | true=>bs7_1166 | false=>bs7_1167),⟨(fun | true=>bs7_1528 | false=>bs7_1529),(fun | true=>bs7_1562 | false=>bs7_1563)⟩⟩
theorem sbb9_0165 : Supported 7 bb9_0165 := (fun | true=>bs7_0948 | false=>bs7_0949)
theorem sbb9_0167 : Supported 7 bb9_0167 := (fun | true=>bs7_0756 | false=>bs7_0757)
theorem sbb9_0168 : Supported 7 bb9_0168 := ⟨(fun | true=>bs7_1176 | false=>bs7_1177),⟨(fun | true=>bs7_1176 | false=>bs7_1177),(fun | true=>bs7_1178 | false=>bs7_1179)⟩⟩
theorem sbb9_0176 : Supported 7 bb9_0176 := (fun | true=>bs7_1170 | false=>bs7_1171)
theorem sbb9_0177 : Supported 7 bb9_0177 := ⟨(fun | true=>bs7_1170 | false=>bs7_1171),⟨(fun | true=>bs7_1544 | false=>bs7_1545),(fun | true=>bs7_1554 | false=>bs7_1555)⟩⟩
theorem sbb9_0182 : Supported 7 bb9_0182 := ⟨(fun | true=>bs7_1176 | false=>bs7_1177),⟨(fun | true=>bs7_1358 | false=>bs7_1359),(fun | true=>bs7_1352 | false=>bs7_1353)⟩⟩
theorem sbb9_0189 : Supported 7 bb9_0189 := ⟨(fun | true=>bs7_1170 | false=>bs7_1171),⟨(fun | true=>bs7_0984 | false=>bs7_0985),(fun | true=>bs7_1178 | false=>bs7_1179)⟩⟩
theorem sbb9_0194 : Supported 7 bb9_0194 := (fun | true=>bs7_0984 | false=>bs7_0985)
theorem sbb9_0197 : Supported 7 bb9_0197 := ⟨⟨(fun | true=>bs7_1176 | false=>bs7_1177),(fun | true=>bs7_1356 | false=>bs7_1357)⟩,(fun | true=>bs7_1556 | false=>bs7_1557)⟩
theorem sbb9_0202 : Supported 7 bb9_0202 := (fun | true=>bs7_1178 | false=>bs7_1179)
theorem sbb9_0203 : Supported 7 bb9_0203 := (fun | true=>bs7_1178 | false=>bs7_1179)
theorem sbb9_0208 : Supported 7 bb9_0208 := ⟨(fun | true=>bs7_0756 | false=>bs7_0757),⟨(fun | true=>bs7_0756 | false=>bs7_0757),(fun | true=>bs7_0984 | false=>bs7_0985)⟩⟩
theorem sbb9_0213 : Supported 7 bb9_0213 := (fun | true=>bs7_1158 | false=>bs7_1159)
theorem sbb9_0214 : Supported 7 bb9_0214 := (fun | true=>bs7_1336 | false=>bs7_1337)
theorem sbb9_0215 : Supported 7 bb9_0215 := (fun | true=>bs7_0756 | false=>bs7_0757)
theorem sbb9_0216 : Supported 7 bb9_0216 := (fun | true=>bs7_1176 | false=>bs7_1177)
theorem sbb9_0220 : Supported 7 bb9_0220 := (fun | true=>bs7_1656 | false=>bs7_1657)
theorem sbb9_0223 : Supported 7 bb9_0223 := (fun | true=>bs7_1652 | false=>bs7_1653)
theorem sbb9_0224 : Supported 7 bb9_0224 := ⟨⟨(fun | true=>bs7_1654 | false=>bs7_1655),(fun | true=>bs7_1648 | false=>bs7_1649)⟩,(fun | true=>bs7_1672 | false=>bs7_1673)⟩
theorem sbb9_0229 : Supported 7 bb9_0229 := (fun | true=>bs7_1772 | false=>bs7_1773)
theorem sbb9_0231 : Supported 7 bb9_0231 := (fun | true=>bs7_1678 | false=>bs7_1679)
theorem sbb9_0233 : Supported 7 bb9_0233 := ⟨⟨(fun | true=>bs7_1692 | false=>bs7_1693),(fun | true=>bs7_1688 | false=>bs7_1689)⟩,(fun | true=>bs7_1688 | false=>bs7_1689)⟩
theorem sbb9_0238 : Supported 7 bb9_0238 := ⟨(fun | true=>bs7_1812 | false=>bs7_1813),(fun | true=>bs7_1802 | false=>bs7_1803)⟩
theorem sbb9_0245 : Supported 7 bb9_0245 := (fun | true=>bs7_1672 | false=>bs7_1673)
theorem sbb9_0247 : Supported 7 bb9_0247 := ⟨(fun | true=>bs7_1802 | false=>bs7_1803),⟨(fun | true=>bs7_1808 | false=>bs7_1809),(fun | true=>bs7_1814 | false=>bs7_1815)⟩⟩
theorem sbb9_0252 : Supported 7 bb9_0252 := ⟨(fun | true=>bs7_1806 | false=>bs7_1807),(fun | true=>bs7_1800 | false=>bs7_1801)⟩
theorem sbb9_0257 : Supported 7 bb9_0257 := (fun | true=>bs7_1678 | false=>bs7_1679)
theorem sbb9_0259 : Supported 7 bb9_0259 := (fun | true=>bs7_1694 | false=>bs7_1695)
theorem sbb9_0260 : Supported 7 bb9_0260 := ⟨⟨(fun | true=>bs7_1700 | false=>bs7_1701),(fun | true=>bs7_1820 | false=>bs7_1821)⟩,(fun | true=>bs7_1702 | false=>bs7_1703)⟩

end
end KiwiLean.S0047.BaseCert
