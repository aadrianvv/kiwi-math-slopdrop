import KiwiLean.S0047.BaseGeo9Part010
import KiwiLean.S0047.BaseSigned7_010
import KiwiLean.S0047.BaseSigned7_011
import KiwiLean.S0047.BaseSigned7_012
import KiwiLean.S0047.BaseSigned7_014
import KiwiLean.S0047.BaseSigned7_015
import KiwiLean.S0047.BaseSigned7_016
import KiwiLean.S0047.BaseSigned7_017
import KiwiLean.S0047.BaseSigned7_021
import KiwiLean.S0047.BaseSigned7_022
import KiwiLean.S0047.BaseSigned7_027
import KiwiLean.S0047.BaseSigned7_028
import KiwiLean.S0047.BaseSigned7_029
import KiwiLean.S0047.BaseSigned7_032
import KiwiLean.S0047.BaseSigned7_037
import KiwiLean.S0047.BaseSigned7_043
import KiwiLean.S0047.BaseSigned7_048
import KiwiLean.S0047.BaseSigned7_049
import KiwiLean.S0047.BaseSigned7_055
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_1440 : Supported 7 bb9_1440 := (fun | true=>bs7_1184 | false=>bs7_1185)
theorem sbb9_1443 : Supported 7 bb9_1443 := ⟨(fun | true=>bs7_0626 | false=>bs7_0627),(fun | true=>bs7_0376 | false=>bs7_0377)⟩
theorem sbb9_1446 : Supported 7 bb9_1446 := ⟨(fun | true=>bs7_0638 | false=>bs7_0639),(fun | true=>bs7_0404 | false=>bs7_0405)⟩
theorem sbb9_1449 : Supported 7 bb9_1449 := (fun | true=>bs7_0574 | false=>bs7_0575)
theorem sbb9_1453 : Supported 7 bb9_1453 := True.intro
theorem sbb9_1455 : Supported 7 bb9_1455 := ⟨(fun | true=>bs7_0602 | false=>bs7_0603),⟨True.intro,(fun | true=>bs7_0376 | false=>bs7_0377)⟩⟩
theorem sbb9_1460 : Supported 7 bb9_1460 := ⟨(fun | true=>bs7_0820 | false=>bs7_0821),⟨True.intro,(fun | true=>bs7_0544 | false=>bs7_0545)⟩⟩
theorem sbb9_1468 : Supported 7 bb9_1468 := True.intro
theorem sbb9_1469 : Supported 7 bb9_1469 := ⟨True.intro,⟨True.intro,True.intro⟩⟩
theorem sbb9_1474 : Supported 7 bb9_1474 := True.intro
theorem sbb9_1476 : Supported 7 bb9_1476 := ⟨(fun | true=>bs7_0510 | false=>bs7_0511),(fun | true=>bs7_0396 | false=>bs7_0397)⟩
theorem sbb9_1479 : Supported 7 bb9_1479 := ⟨(fun | true=>bs7_0516 | false=>bs7_0517),(fun | true=>bs7_0434 | false=>bs7_0435)⟩
theorem sbb9_1488 : Supported 7 bb9_1488 := ⟨(fun | true=>bs7_0374 | false=>bs7_0375),(fun | true=>bs7_0544 | false=>bs7_0545)⟩
theorem sbb9_1491 : Supported 7 bb9_1491 := ⟨(fun | true=>bs7_0544 | false=>bs7_0545),(fun | true=>bs7_0574 | false=>bs7_0575)⟩
theorem sbb9_1494 : Supported 7 bb9_1494 := ⟨⟨(fun | true=>bs7_0988 | false=>bs7_0989),(fun | true=>bs7_1040 | false=>bs7_1041)⟩,(fun | true=>bs7_0602 | false=>bs7_0603)⟩
theorem sbb9_1499 : Supported 7 bb9_1499 := ⟨(fun | true=>bs7_1052 | false=>bs7_1053),(fun | true=>bs7_0396 | false=>bs7_0397)⟩
theorem sbb9_1503 : Supported 7 bb9_1503 := (fun | true=>bs7_1052 | false=>bs7_1053)
theorem sbb9_1505 : Supported 7 bb9_1505 := ⟨⟨(fun | true=>bs7_0760 | false=>bs7_0761),(fun | true=>bs7_0764 | false=>bs7_0765)⟩,(fun | true=>bs7_0764 | false=>bs7_0765)⟩
theorem sbb9_1510 : Supported 7 bb9_1510 := (fun | true=>bs7_0562 | false=>bs7_0563)
theorem sbb9_1514 : Supported 7 bb9_1514 := ⟨⟨(fun | true=>bs7_0986 | false=>bs7_0987),(fun | true=>bs7_0990 | false=>bs7_0991)⟩,(fun | true=>bs7_0990 | false=>bs7_0991)⟩
theorem sbb9_1519 : Supported 7 bb9_1519 := ⟨⟨(fun | true=>bs7_1180 | false=>bs7_1181),(fun | true=>bs7_1184 | false=>bs7_1185)⟩,(fun | true=>bs7_1184 | false=>bs7_1185)⟩
theorem sbb9_1524 : Supported 7 bb9_1524 := (fun | true=>bs7_0990 | false=>bs7_0991)
theorem sbb9_1525 : Supported 7 bb9_1525 := (fun | true=>bs7_0434 | false=>bs7_0435)
theorem sbb9_1531 : Supported 7 bb9_1531 := ⟨(fun | true=>bs7_0760 | false=>bs7_0761),(fun | true=>bs7_1006 | false=>bs7_1007)⟩
theorem sbb9_1534 : Supported 7 bb9_1534 := ⟨(fun | true=>bs7_0986 | false=>bs7_0987),(fun | true=>bs7_1040 | false=>bs7_1041)⟩
theorem sbb9_1537 : Supported 7 bb9_1537 := ⟨⟨(fun | true=>bs7_0988 | false=>bs7_0989),(fun | true=>bs7_1040 | false=>bs7_1041)⟩,(fun | true=>bs7_1006 | false=>bs7_1007)⟩
theorem sbb9_1542 : Supported 7 bb9_1542 := ⟨⟨(fun | true=>bs7_0986 | false=>bs7_0987),(fun | true=>bs7_1182 | false=>bs7_1183)⟩,(fun | true=>bs7_1182 | false=>bs7_1183)⟩
theorem sbb9_1548 : Supported 7 bb9_1548 := ⟨⟨(fun | true=>bs7_1180 | false=>bs7_1181),(fun | true=>bs7_1566 | false=>bs7_1567)⟩,(fun | true=>bs7_1362 | false=>bs7_1363)⟩
theorem sbb9_1553 : Supported 7 bb9_1553 := (fun | true=>bs7_1360 | false=>bs7_1361)
theorem sbb9_1556 : Supported 7 bb9_1556 := ⟨⟨(fun | true=>bs7_0780 | false=>bs7_0781),(fun | true=>bs7_1040 | false=>bs7_1041)⟩,(fun | true=>bs7_0434 | false=>bs7_0435)⟩
theorem sbb9_1561 : Supported 7 bb9_1561 := (fun | true=>bs7_1008 | false=>bs7_1009)
theorem sbb9_1562 : Supported 7 bb9_1562 := (fun | true=>bs7_0434 | false=>bs7_0435)
theorem sbb9_1566 : Supported 7 bb9_1566 := ⟨⟨(fun | true=>bs7_0972 | false=>bs7_0973),(fun | true=>bs7_0976 | false=>bs7_0977)⟩,(fun | true=>bs7_1174 | false=>bs7_1175)⟩
theorem sbb9_1572 : Supported 7 bb9_1572 := ⟨⟨(fun | true=>bs7_1762 | false=>bs7_1763),(fun | true=>bs7_1780 | false=>bs7_1781)⟩,(fun | true=>bs7_1780 | false=>bs7_1781)⟩
theorem sbb9_1578 : Supported 7 bb9_1578 := (fun | true=>bs7_1986 | false=>bs7_1987)
theorem sbb9_1581 : Supported 7 bb9_1581 := (fun | true=>bs7_1986 | false=>bs7_1987)

end
end KiwiLean.S0047.BaseCert
