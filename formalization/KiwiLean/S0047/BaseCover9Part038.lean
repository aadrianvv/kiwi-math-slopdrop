import KiwiLean.S0047.BaseGeo9Part038
import KiwiLean.S0047.BaseSigned7_004
import KiwiLean.S0047.BaseSigned7_005
import KiwiLean.S0047.BaseSigned7_007
import KiwiLean.S0047.BaseSigned7_010
import KiwiLean.S0047.BaseSigned7_012
import KiwiLean.S0047.BaseSigned7_015
import KiwiLean.S0047.BaseSigned7_027
import KiwiLean.S0047.BaseSigned7_028
import KiwiLean.S0047.BaseSigned7_029
import KiwiLean.S0047.BaseSigned7_033
import KiwiLean.S0047.BaseSigned7_034
import KiwiLean.S0047.BaseSigned7_038
import KiwiLean.S0047.BaseSigned7_039
import KiwiLean.S0047.BaseSigned7_047
import KiwiLean.S0047.BaseSigned7_048
import KiwiLean.S0047.BaseSigned7_049
import KiwiLean.S0047.BaseSigned7_050
import KiwiLean.S0047.BaseSigned7_051
import KiwiLean.S0047.BaseSigned7_054
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_5361 : Supported 7 bb9_5361 := (fun | true=>bs7_1410 | false=>bs7_1411)
theorem sbb9_5362 : Supported 7 bb9_5362 := ⟨(fun | true=>bs7_1388 | false=>bs7_1389),(fun | true=>bs7_0558 | false=>bs7_0559)⟩
theorem sbb9_5369 : Supported 7 bb9_5369 := ⟨(fun | true=>bs7_0558 | false=>bs7_0559),(fun | true=>bs7_1002 | false=>bs7_1003)⟩
theorem sbb9_5372 : Supported 7 bb9_5372 := ⟨⟨(fun | true=>bs7_1046 | false=>bs7_1047),(fun | true=>bs7_1240 | false=>bs7_1241)⟩,(fun | true=>bs7_1016 | false=>bs7_1017)⟩
theorem sbb9_5377 : Supported 7 bb9_5377 := ⟨(fun | true=>bs7_0178 | false=>bs7_0179),(fun | true=>bs7_0440 | false=>bs7_0441)⟩
theorem sbb9_5380 : Supported 7 bb9_5380 := (fun | true=>bs7_0278 | false=>bs7_0279)
theorem sbb9_5383 : Supported 7 bb9_5383 := ⟨⟨(fun | true=>bs7_1002 | false=>bs7_1003),(fun | true=>bs7_1386 | false=>bs7_1387)⟩,(fun | true=>bs7_1386 | false=>bs7_1387)⟩
theorem sbb9_5388 : Supported 7 bb9_5388 := (fun | true=>bs7_1196 | false=>bs7_1197)
theorem sbb9_5389 : Supported 7 bb9_5389 := (fun | true=>bs7_0190 | false=>bs7_0191)
theorem sbb9_5396 : Supported 7 bb9_5396 := ⟨⟨(fun | true=>bs7_1372 | false=>bs7_1373),(fun | true=>bs7_0552 | false=>bs7_0553)⟩,(fun | true=>bs7_0558 | false=>bs7_0559)⟩
theorem sbb9_5401 : Supported 7 bb9_5401 := ⟨⟨(fun | true=>bs7_1368 | false=>bs7_1369),(fun | true=>bs7_1370 | false=>bs7_1371)⟩,(fun | true=>bs7_1002 | false=>bs7_1003)⟩
theorem sbb9_5406 : Supported 7 bb9_5406 := ⟨⟨(fun | true=>bs7_1718 | false=>bs7_1719),(fun | true=>bs7_1198 | false=>bs7_1199)⟩,(fun | true=>bs7_0386 | false=>bs7_0387)⟩
theorem sbb9_5414 : Supported 7 bb9_5414 := ⟨⟨(fun | true=>bs7_1370 | false=>bs7_1371),(fun | true=>bs7_1716 | false=>bs7_1717)⟩,(fun | true=>bs7_1196 | false=>bs7_1197)⟩
theorem sbb9_5419 : Supported 7 bb9_5419 := ⟨(fun | true=>bs7_1194 | false=>bs7_1195),(fun | true=>bs7_1718 | false=>bs7_1719)⟩
theorem sbb9_5423 : Supported 7 bb9_5423 := ⟨(fun | true=>bs7_1194 | false=>bs7_1195),(fun | true=>bs7_1718 | false=>bs7_1719)⟩
theorem sbb9_5426 : Supported 7 bb9_5426 := ⟨(fun | true=>bs7_1374 | false=>bs7_1375),(fun | true=>bs7_1832 | false=>bs7_1833)⟩
theorem sbb9_5429 : Supported 7 bb9_5429 := ⟨⟨(fun | true=>bs7_1968 | false=>bs7_1969),(fun | true=>bs7_1374 | false=>bs7_1375)⟩,(fun | true=>bs7_1832 | false=>bs7_1833)⟩
theorem sbb9_5438 : Supported 7 bb9_5438 := ⟨(fun | true=>bs7_1370 | false=>bs7_1371),(fun | true=>bs7_1196 | false=>bs7_1197)⟩
theorem sbb9_5441 : Supported 7 bb9_5441 := ⟨(fun | true=>bs7_1194 | false=>bs7_1195),(fun | true=>bs7_1374 | false=>bs7_1375)⟩
theorem sbb9_5445 : Supported 7 bb9_5445 := ⟨(fun | true=>bs7_1374 | false=>bs7_1375),(fun | true=>bs7_1718 | false=>bs7_1719)⟩
theorem sbb9_5448 : Supported 7 bb9_5448 := ⟨⟨(fun | true=>bs7_1840 | false=>bs7_1841),(fun | true=>bs7_1864 | false=>bs7_1865)⟩,(fun | true=>bs7_1832 | false=>bs7_1833)⟩
theorem sbb9_5454 : Supported 7 bb9_5454 := ⟨(fun | true=>bs7_1730 | false=>bs7_1731),(fun | true=>bs7_1194 | false=>bs7_1195)⟩
theorem sbb9_5457 : Supported 7 bb9_5457 := ⟨(fun | true=>bs7_1718 | false=>bs7_1719),(fun | true=>bs7_1728 | false=>bs7_1729)⟩
theorem sbb9_5460 : Supported 7 bb9_5460 := ⟨(fun | true=>bs7_1948 | false=>bs7_1949),(fun | true=>bs7_1374 | false=>bs7_1375)⟩
theorem sbb9_5469 : Supported 7 bb9_5469 := ⟨(fun | true=>bs7_1190 | false=>bs7_1191),(fun | true=>bs7_1002 | false=>bs7_1003)⟩
theorem sbb9_5472 : Supported 7 bb9_5472 := ⟨(fun | true=>bs7_1370 | false=>bs7_1371),(fun | true=>bs7_1196 | false=>bs7_1197)⟩
theorem sbb9_5475 : Supported 7 bb9_5475 := ⟨(fun | true=>bs7_1370 | false=>bs7_1371),(fun | true=>bs7_1196 | false=>bs7_1197)⟩
theorem sbb9_5478 : Supported 7 bb9_5478 := ⟨(fun | true=>bs7_1374 | false=>bs7_1375),(fun | true=>bs7_1728 | false=>bs7_1729)⟩
theorem sbb9_5483 : Supported 7 bb9_5483 := ⟨(fun | true=>bs7_1194 | false=>bs7_1195),(fun | true=>bs7_1374 | false=>bs7_1375)⟩
theorem sbb9_5486 : Supported 7 bb9_5486 := ⟨⟨(fun | true=>bs7_1718 | false=>bs7_1719),(fun | true=>bs7_1756 | false=>bs7_1757)⟩,(fun | true=>bs7_1728 | false=>bs7_1729)⟩
theorem sbb9_5491 : Supported 7 bb9_5491 := ⟨⟨(fun | true=>bs7_1374 | false=>bs7_1375),(fun | true=>bs7_1718 | false=>bs7_1719)⟩,(fun | true=>bs7_1832 | false=>bs7_1833)⟩
theorem sbb9_5499 : Supported 7 bb9_5499 := ⟨(fun | true=>bs7_1194 | false=>bs7_1195),(fun | true=>bs7_1718 | false=>bs7_1719)⟩
theorem sbb9_5503 : Supported 7 bb9_5503 := ⟨⟨(fun | true=>bs7_1738 | false=>bs7_1739),(fun | true=>bs7_1754 | false=>bs7_1755)⟩,(fun | true=>bs7_1778 | false=>bs7_1779)⟩
theorem sbb9_5508 : Supported 7 bb9_5508 := (fun | true=>bs7_1728 | false=>bs7_1729)
theorem sbb9_5510 : Supported 7 bb9_5510 := ⟨⟨(fun | true=>bs7_1738 | false=>bs7_1739),(fun | true=>bs7_1778 | false=>bs7_1779)⟩,(fun | true=>bs7_1728 | false=>bs7_1729)⟩
theorem sbb9_5515 : Supported 7 bb9_5515 := (fun | true=>bs7_1756 | false=>bs7_1757)

end
end KiwiLean.S0047.BaseCert
