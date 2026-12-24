import KiwiLean.S0047.BaseGeo8Part010
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_003
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_005
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_009
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.BaseSigned6_013
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_016
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.BaseSigned6_018
import KiwiLean.S0047.BaseSigned6_019
import KiwiLean.S0047.BaseSigned6_020
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb8_1450 : Supported 6 bb8_1450 := ⟨⟨(fun | true=>bs6_0271 | false=>bs6_0272),(fun | true=>bs6_0214 | false=>bs6_0215)⟩,(fun | true=>bs6_0373 | false=>bs6_0374)⟩
theorem sbb8_1458 : Supported 6 bb8_1458 := ⟨⟨(fun | true=>bs6_0158 | false=>bs6_0159),(fun | true=>bs6_0164 | false=>bs6_0165)⟩,(fun | true=>bs6_0084 | false=>bs6_0085)⟩
theorem sbb8_1463 : Supported 6 bb8_1463 := (fun | true=>bs6_0110 | false=>bs6_0111)
theorem sbb8_1464 : Supported 6 bb8_1464 := ⟨⟨(fun | true=>bs6_0084 | false=>bs6_0085),(fun | true=>bs6_0373 | false=>bs6_0374)⟩,(fun | true=>bs6_0176 | false=>bs6_0177)⟩
theorem sbb8_1470 : Supported 6 bb8_1470 := ⟨⟨(fun | true=>bs6_0084 | false=>bs6_0085),(fun | true=>bs6_0373 | false=>bs6_0374)⟩,(fun | true=>bs6_0176 | false=>bs6_0177)⟩
theorem sbb8_1475 : Supported 6 bb8_1475 := (fun | true=>bs6_0176 | false=>bs6_0177)
theorem sbb8_1482 : Supported 6 bb8_1482 := ⟨(fun | true=>bs6_0154 | false=>bs6_0155),⟨(fun | true=>bs6_0552 | false=>bs6_0553),(fun | true=>bs6_0554 | false=>bs6_0555)⟩⟩
theorem sbb8_1487 : Supported 6 bb8_1487 := ⟨(fun | true=>bs6_0357 | false=>bs6_0358),⟨(fun | true=>bs6_0627 | false=>bs6_0628),(fun | true=>bs6_0629 | false=>bs6_0630)⟩⟩
theorem sbb8_1493 : Supported 6 bb8_1493 := ⟨(fun | true=>bs6_0597 | false=>bs6_0598),(fun | true=>bs6_0369 | false=>bs6_0370)⟩
theorem sbb8_1496 : Supported 6 bb8_1496 := ⟨(fun | true=>bs6_0665 | false=>bs6_0666),(fun | true=>bs6_0462 | false=>bs6_0463)⟩
theorem sbb8_1500 : Supported 6 bb8_1500 := ⟨⟨(fun | true=>bs6_0363 | false=>bs6_0364),(fun | true=>bs6_0456 | false=>bs6_0457)⟩,(fun | true=>bs6_0180 | false=>bs6_0181)⟩
theorem sbb8_1505 : Supported 6 bb8_1505 := (fun | true=>bs6_0188 | false=>bs6_0189)
theorem sbb8_1508 : Supported 6 bb8_1508 := ⟨⟨(fun | true=>bs6_0450 | false=>bs6_0451),(fun | true=>bs6_0627 | false=>bs6_0628)⟩,(fun | true=>bs6_0691 | false=>bs6_0692)⟩
theorem sbb8_1513 : Supported 6 bb8_1513 := ⟨⟨(fun | true=>bs6_0627 | false=>bs6_0628),(fun | true=>bs6_0747 | false=>bs6_0748)⟩,(fun | true=>bs6_0693 | false=>bs6_0694)⟩
theorem sbb8_1518 : Supported 6 bb8_1518 := (fun | true=>bs6_0178 | false=>bs6_0179)
theorem sbb8_1523 : Supported 6 bb8_1523 := ⟨(fun | true=>bs6_0357 | false=>bs6_0358),(fun | true=>bs6_0552 | false=>bs6_0553)⟩
theorem sbb8_1526 : Supported 6 bb8_1526 := ⟨(fun | true=>bs6_0450 | false=>bs6_0451),(fun | true=>bs6_0564 | false=>bs6_0565)⟩
theorem sbb8_1530 : Supported 6 bb8_1530 := ⟨⟨(fun | true=>bs6_0627 | false=>bs6_0628),(fun | true=>bs6_0691 | false=>bs6_0692)⟩,(fun | true=>bs6_0691 | false=>bs6_0692)⟩
theorem sbb8_1535 : Supported 6 bb8_1535 := (fun | true=>bs6_0747 | false=>bs6_0748)
theorem sbb8_1539 : Supported 6 bb8_1539 := ⟨(fun | true=>bs6_0552 | false=>bs6_0553),(fun | true=>bs6_0582 | false=>bs6_0583)⟩
theorem sbb8_1542 : Supported 6 bb8_1542 := ⟨(fun | true=>bs6_0627 | false=>bs6_0628),(fun | true=>bs6_0639 | false=>bs6_0640)⟩
theorem sbb8_1545 : Supported 6 bb8_1545 := ⟨⟨(fun | true=>bs6_0554 | false=>bs6_0555),(fun | true=>bs6_0629 | false=>bs6_0630)⟩,(fun | true=>bs6_0582 | false=>bs6_0583)⟩
theorem sbb8_1550 : Supported 6 bb8_1550 := (fun | true=>bs6_0691 | false=>bs6_0692)
theorem sbb8_1554 : Supported 6 bb8_1554 := ⟨⟨(fun | true=>bs6_0454 | false=>bs6_0455),(fun | true=>bs6_0472 | false=>bs6_0473)⟩,(fun | true=>bs6_0464 | false=>bs6_0465)⟩
theorem sbb8_1559 : Supported 6 bb8_1559 := (fun | true=>bs6_0180 | false=>bs6_0181)
theorem sbb8_1560 : Supported 6 bb8_1560 := (fun | true=>bs6_0375 | false=>bs6_0376)
theorem sbb8_1561 : Supported 6 bb8_1561 := (fun | true=>bs6_0178 | false=>bs6_0179)
theorem sbb8_1566 : Supported 6 bb8_1566 := ⟨⟨(fun | true=>bs6_0450 | false=>bs6_0451),(fun | true=>bs6_0554 | false=>bs6_0555)⟩,(fun | true=>bs6_0691 | false=>bs6_0692)⟩
theorem sbb8_1571 : Supported 6 bb8_1571 := ⟨⟨(fun | true=>bs6_0554 | false=>bs6_0555),(fun | true=>bs6_0693 | false=>bs6_0694)⟩,(fun | true=>bs6_0582 | false=>bs6_0583)⟩
theorem sbb8_1576 : Supported 6 bb8_1576 := (fun | true=>bs6_0178 | false=>bs6_0179)
theorem sbb8_1581 : Supported 6 bb8_1581 := ⟨(fun | true=>bs6_0552 | false=>bs6_0553),(fun | true=>bs6_0458 | false=>bs6_0459)⟩
theorem sbb8_1584 : Supported 6 bb8_1584 := ⟨(fun | true=>bs6_0554 | false=>bs6_0555),(fun | true=>bs6_0568 | false=>bs6_0569)⟩
theorem sbb8_1587 : Supported 6 bb8_1587 := ⟨⟨(fun | true=>bs6_0627 | false=>bs6_0628),(fun | true=>bs6_0633 | false=>bs6_0634)⟩,(fun | true=>bs6_0556 | false=>bs6_0557)⟩
theorem sbb8_1592 : Supported 6 bb8_1592 := (fun | true=>bs6_0556 | false=>bs6_0557)
theorem sbb8_1593 : Supported 6 bb8_1593 := (fun | true=>bs6_0373 | false=>bs6_0374)
theorem sbb8_1598 : Supported 6 bb8_1598 := ⟨(fun | true=>bs6_0552 | false=>bs6_0553),(fun | true=>bs6_0582 | false=>bs6_0583)⟩

end
end KiwiLean.S0047.BaseCert
