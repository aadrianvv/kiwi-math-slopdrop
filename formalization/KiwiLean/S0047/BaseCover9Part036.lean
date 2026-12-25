import KiwiLean.S0047.BaseGeo9Part036
import KiwiLean.S0047.BaseSigned7_021
import KiwiLean.S0047.BaseSigned7_022
import KiwiLean.S0047.BaseSigned7_027
import KiwiLean.S0047.BaseSigned7_028
import KiwiLean.S0047.BaseSigned7_029
import KiwiLean.S0047.BaseSigned7_030
import KiwiLean.S0047.BaseSigned7_033
import KiwiLean.S0047.BaseSigned7_034
import KiwiLean.S0047.BaseSigned7_035
import KiwiLean.S0047.BaseSigned7_038
import KiwiLean.S0047.BaseSigned7_039
import KiwiLean.S0047.BaseSigned7_040
import KiwiLean.S0047.BaseSigned7_041
import KiwiLean.S0047.BaseSigned7_042
import KiwiLean.S0047.BaseSigned7_043
import KiwiLean.S0047.BaseSigned7_044
import KiwiLean.S0047.BaseSigned7_045
import KiwiLean.S0047.BaseSigned7_046
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_5064 : Supported 7 bb9_5064 := ⟨⟨(fun | true=>bs7_1606 | false=>bs7_1607),(fun | true=>bs7_1650 | false=>bs7_1651)⟩,(fun | true=>bs7_1650 | false=>bs7_1651)⟩
theorem sbb9_5069 : Supported 7 bb9_5069 := (fun | true=>bs7_1650 | false=>bs7_1651)
theorem sbb9_5071 : Supported 7 bb9_5071 := ⟨(fun | true=>bs7_1518 | false=>bs7_1519),(fun | true=>bs7_1470 | false=>bs7_1471)⟩
theorem sbb9_5076 : Supported 7 bb9_5076 := ⟨⟨(fun | true=>bs7_1214 | false=>bs7_1215),(fun | true=>bs7_1392 | false=>bs7_1393)⟩,(fun | true=>bs7_1448 | false=>bs7_1449)⟩
theorem sbb9_5081 : Supported 7 bb9_5081 := (fun | true=>bs7_1424 | false=>bs7_1425)
theorem sbb9_5083 : Supported 7 bb9_5083 := ⟨⟨(fun | true=>bs7_1030 | false=>bs7_1031),(fun | true=>bs7_1262 | false=>bs7_1263)⟩,(fun | true=>bs7_1058 | false=>bs7_1059)⟩
theorem sbb9_5088 : Supported 7 bb9_5088 := (fun | true=>bs7_1250 | false=>bs7_1251)
theorem sbb9_5093 : Supported 7 bb9_5093 := ⟨(fun | true=>bs7_1540 | false=>bs7_1541),(fun | true=>bs7_1518 | false=>bs7_1519)⟩
theorem sbb9_5096 : Supported 7 bb9_5096 := ⟨(fun | true=>bs7_1532 | false=>bs7_1533),(fun | true=>bs7_1456 | false=>bs7_1457)⟩
theorem sbb9_5100 : Supported 7 bb9_5100 := ⟨(fun | true=>bs7_1476 | false=>bs7_1477),(fun | true=>bs7_1400 | false=>bs7_1401)⟩
theorem sbb9_5104 : Supported 7 bb9_5104 := ⟨⟨(fun | true=>bs7_0768 | false=>bs7_0769),(fun | true=>bs7_0800 | false=>bs7_0801)⟩,(fun | true=>bs7_0796 | false=>bs7_0797)⟩
theorem sbb9_5109 : Supported 7 bb9_5109 := (fun | true=>bs7_1204 | false=>bs7_1205)
theorem sbb9_5112 : Supported 7 bb9_5112 := ⟨⟨(fun | true=>bs7_1224 | false=>bs7_1225),(fun | true=>bs7_1400 | false=>bs7_1401)⟩,(fun | true=>bs7_1420 | false=>bs7_1421)⟩
theorem sbb9_5117 : Supported 7 bb9_5117 := (fun | true=>bs7_1074 | false=>bs7_1075)
theorem sbb9_5118 : Supported 7 bb9_5118 := (fun | true=>bs7_1098 | false=>bs7_1099)
theorem sbb9_5122 : Supported 7 bb9_5122 := ⟨⟨(fun | true=>bs7_0784 | false=>bs7_0785),(fun | true=>bs7_1204 | false=>bs7_1205)⟩,(fun | true=>bs7_1408 | false=>bs7_1409)⟩
theorem sbb9_5128 : Supported 7 bb9_5128 := ⟨(fun | true=>bs7_1382 | false=>bs7_1383),(fun | true=>bs7_1606 | false=>bs7_1607)⟩
theorem sbb9_5131 : Supported 7 bb9_5131 := ⟨(fun | true=>bs7_1626 | false=>bs7_1627),(fun | true=>bs7_1662 | false=>bs7_1663)⟩
theorem sbb9_5134 : Supported 7 bb9_5134 := ⟨⟨(fun | true=>bs7_1224 | false=>bs7_1225),(fun | true=>bs7_1598 | false=>bs7_1599)⟩,(fun | true=>bs7_1430 | false=>bs7_1431)⟩
theorem sbb9_5139 : Supported 7 bb9_5139 := ⟨⟨(fun | true=>bs7_1670 | false=>bs7_1671),(fun | true=>bs7_1586 | false=>bs7_1587)⟩,(fun | true=>bs7_1420 | false=>bs7_1421)⟩
theorem sbb9_5150 : Supported 7 bb9_5150 := ⟨(fun | true=>bs7_0994 | false=>bs7_0995),(fun | true=>bs7_1368 | false=>bs7_1369)⟩
theorem sbb9_5153 : Supported 7 bb9_5153 := ⟨(fun | true=>bs7_1392 | false=>bs7_1393),(fun | true=>bs7_1400 | false=>bs7_1401)⟩
theorem sbb9_5156 : Supported 7 bb9_5156 := ⟨(fun | true=>bs7_1368 | false=>bs7_1369),⟨(fun | true=>bs7_1416 | false=>bs7_1417),(fun | true=>bs7_1420 | false=>bs7_1421)⟩⟩
theorem sbb9_5161 : Supported 7 bb9_5161 := ⟨(fun | true=>bs7_1466 | false=>bs7_1467),(fun | true=>bs7_1056 | false=>bs7_1057)⟩
theorem sbb9_5165 : Supported 7 bb9_5165 := (fun | true=>bs7_1490 | false=>bs7_1491)
theorem sbb9_5167 : Supported 7 bb9_5167 := ⟨(fun | true=>bs7_1456 | false=>bs7_1457),(fun | true=>bs7_1214 | false=>bs7_1215)⟩
theorem sbb9_5171 : Supported 7 bb9_5171 := ⟨⟨(fun | true=>bs7_1408 | false=>bs7_1409),(fun | true=>bs7_1476 | false=>bs7_1477)⟩,(fun | true=>bs7_1452 | false=>bs7_1453)⟩
theorem sbb9_5176 : Supported 7 bb9_5176 := (fun | true=>bs7_1416 | false=>bs7_1417)
theorem sbb9_5181 : Supported 7 bb9_5181 := ⟨(fun | true=>bs7_1188 | false=>bs7_1189),(fun | true=>bs7_1574 | false=>bs7_1575)⟩
theorem sbb9_5184 : Supported 7 bb9_5184 := ⟨(fun | true=>bs7_1594 | false=>bs7_1595),(fun | true=>bs7_1598 | false=>bs7_1599)⟩
theorem sbb9_5188 : Supported 7 bb9_5188 := ⟨(fun | true=>bs7_1368 | false=>bs7_1369),(fun | true=>bs7_1586 | false=>bs7_1587)⟩
theorem sbb9_5191 : Supported 7 bb9_5191 := ⟨(fun | true=>bs7_1612 | false=>bs7_1613),(fun | true=>bs7_1616 | false=>bs7_1617)⟩
theorem sbb9_5196 : Supported 7 bb9_5196 := ⟨(fun | true=>bs7_1574 | false=>bs7_1575),(fun | true=>bs7_1606 | false=>bs7_1607)⟩
theorem sbb9_5199 : Supported 7 bb9_5199 := ⟨(fun | true=>bs7_1586 | false=>bs7_1587),(fun | true=>bs7_1626 | false=>bs7_1627)⟩
theorem sbb9_5202 : Supported 7 bb9_5202 := (fun | true=>bs7_1598 | false=>bs7_1599)
theorem sbb9_5204 : Supported 7 bb9_5204 := ⟨⟨(fun | true=>bs7_1606 | false=>bs7_1607),(fun | true=>bs7_1650 | false=>bs7_1651)⟩,(fun | true=>bs7_1598 | false=>bs7_1599)⟩

end
end KiwiLean.S0047.BaseCert
