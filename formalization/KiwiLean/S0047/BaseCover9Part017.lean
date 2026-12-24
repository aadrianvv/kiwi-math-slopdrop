import KiwiLean.S0047.BaseGeo9Part017
import KiwiLean.S0047.BaseSigned7_006
import KiwiLean.S0047.BaseSigned7_007
import KiwiLean.S0047.BaseSigned7_010
import KiwiLean.S0047.BaseSigned7_011
import KiwiLean.S0047.BaseSigned7_012
import KiwiLean.S0047.BaseSigned7_013
import KiwiLean.S0047.BaseSigned7_014
import KiwiLean.S0047.BaseSigned7_015
import KiwiLean.S0047.BaseSigned7_017
import KiwiLean.S0047.BaseSigned7_018
import KiwiLean.S0047.BaseSigned7_021
import KiwiLean.S0047.BaseSigned7_022
import KiwiLean.S0047.BaseSigned7_027
import KiwiLean.S0047.BaseSigned7_028
import KiwiLean.S0047.BaseSigned7_030
import KiwiLean.S0047.BaseSigned7_033
import KiwiLean.S0047.BaseSigned7_034
import KiwiLean.S0047.BaseSigned7_038
import KiwiLean.S0047.BaseSigned7_039
import KiwiLean.S0047.BaseSigned7_043
import KiwiLean.S0047.BaseSigned7_044
import KiwiLean.S0047.BaseSigned7_047
import KiwiLean.S0047.BaseSigned7_048
import KiwiLean.S0047.BaseSigned7_050
import KiwiLean.S0047.BaseSigned7_051
import KiwiLean.S0047.BaseSigned7_053
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_2428 : Supported 7 bb9_2428 := (fun | true=>bs7_1590 | false=>bs7_1591)
theorem sbb9_2430 : Supported 7 bb9_2430 := ⟨⟨(fun | true=>bs7_1388 | false=>bs7_1389),(fun | true=>bs7_1608 | false=>bs7_1609)⟩,(fun | true=>bs7_1728 | false=>bs7_1729)⟩
theorem sbb9_2435 : Supported 7 bb9_2435 := (fun | true=>bs7_1412 | false=>bs7_1413)
theorem sbb9_2439 : Supported 7 bb9_2439 := ⟨(fun | true=>bs7_1388 | false=>bs7_1389),⟨(fun | true=>bs7_1580 | false=>bs7_1581),(fun | true=>bs7_1590 | false=>bs7_1591)⟩⟩
theorem sbb9_2444 : Supported 7 bb9_2444 := (fun | true=>bs7_1590 | false=>bs7_1591)
theorem sbb9_2445 : Supported 7 bb9_2445 := ⟨⟨(fun | true=>bs7_1920 | false=>bs7_1921),(fun | true=>bs7_1580 | false=>bs7_1581)⟩,(fun | true=>bs7_1720 | false=>bs7_1721)⟩
theorem sbb9_2450 : Supported 7 bb9_2450 := ⟨⟨(fun | true=>bs7_1920 | false=>bs7_1921),(fun | true=>bs7_1388 | false=>bs7_1389)⟩,(fun | true=>bs7_1590 | false=>bs7_1591)⟩
theorem sbb9_2460 : Supported 7 bb9_2460 := (fun | true=>bs7_0432 | false=>bs7_0433)
theorem sbb9_2462 : Supported 7 bb9_2462 := (fun | true=>bs7_0432 | false=>bs7_0433)
theorem sbb9_2464 : Supported 7 bb9_2464 := ⟨True.intro,(fun | true=>bs7_0790 | false=>bs7_0791)⟩
theorem sbb9_2467 : Supported 7 bb9_2467 := ⟨True.intro,(fun | true=>bs7_0816 | false=>bs7_0817)⟩
theorem sbb9_2470 : Supported 7 bb9_2470 := ⟨(fun | true=>bs7_1208 | false=>bs7_1209),(fun | true=>bs7_0572 | false=>bs7_0573)⟩
theorem sbb9_2476 : Supported 7 bb9_2476 := (fun | true=>bs7_0470 | false=>bs7_0471)
theorem sbb9_2477 : Supported 7 bb9_2477 := ⟨(fun | true=>bs7_0470 | false=>bs7_0471),⟨True.intro,(fun | true=>bs7_0814 | false=>bs7_0815)⟩⟩
theorem sbb9_2483 : Supported 7 bb9_2483 := ⟨(fun | true=>bs7_1206 | false=>bs7_1207),(fun | true=>bs7_0788 | false=>bs7_0789)⟩
theorem sbb9_2486 : Supported 7 bb9_2486 := ⟨(fun | true=>bs7_0788 | false=>bs7_0789),⟨(fun | true=>bs7_0788 | false=>bs7_0789),(fun | true=>bs7_1014 | false=>bs7_1015)⟩⟩
theorem sbb9_2491 : Supported 7 bb9_2491 := (fun | true=>bs7_0238 | false=>bs7_0239)
theorem sbb9_2495 : Supported 7 bb9_2495 := (fun | true=>bs7_0646 | false=>bs7_0647)
theorem sbb9_2497 : Supported 7 bb9_2497 := ⟨(fun | true=>bs7_0488 | false=>bs7_0489),⟨(fun | true=>bs7_1086 | false=>bs7_1087),(fun | true=>bs7_1238 | false=>bs7_1239)⟩⟩
theorem sbb9_2502 : Supported 7 bb9_2502 := (fun | true=>bs7_0512 | false=>bs7_0513)
theorem sbb9_2503 : Supported 7 bb9_2503 := (fun | true=>bs7_0512 | false=>bs7_0513)
theorem sbb9_2505 : Supported 7 bb9_2505 := ⟨True.intro,(fun | true=>bs7_0268 | false=>bs7_0269)⟩
theorem sbb9_2509 : Supported 7 bb9_2509 := (fun | true=>bs7_0268 | false=>bs7_0269)
theorem sbb9_2512 : Supported 7 bb9_2512 := ⟨(fun | true=>bs7_0450 | false=>bs7_0451),⟨True.intro,(fun | true=>bs7_0676 | false=>bs7_0677)⟩⟩
theorem sbb9_2517 : Supported 7 bb9_2517 := (fun | true=>bs7_0430 | false=>bs7_0431)
theorem sbb9_2518 : Supported 7 bb9_2518 := (fun | true=>bs7_0430 | false=>bs7_0431)
theorem sbb9_2524 : Supported 7 bb9_2524 := ⟨(fun | true=>bs7_0392 | false=>bs7_0393),(fun | true=>bs7_0402 | false=>bs7_0403)⟩
theorem sbb9_2527 : Supported 7 bb9_2527 := ⟨(fun | true=>bs7_0402 | false=>bs7_0403),⟨(fun | true=>bs7_0776 | false=>bs7_0777),(fun | true=>bs7_1002 | false=>bs7_1003)⟩⟩
theorem sbb9_2532 : Supported 7 bb9_2532 := ⟨(fun | true=>bs7_1194 | false=>bs7_1195),(fun | true=>bs7_0392 | false=>bs7_0393)⟩
theorem sbb9_2536 : Supported 7 bb9_2536 := ⟨(fun | true=>bs7_1372 | false=>bs7_1373),(fun | true=>bs7_0402 | false=>bs7_0403)⟩
theorem sbb9_2539 : Supported 7 bb9_2539 := ⟨(fun | true=>bs7_1206 | false=>bs7_1207),(fun | true=>bs7_0402 | false=>bs7_0403)⟩
theorem sbb9_2542 : Supported 7 bb9_2542 := ⟨(fun | true=>bs7_1408 | false=>bs7_1409),(fun | true=>bs7_0430 | false=>bs7_0431)⟩
theorem sbb9_2548 : Supported 7 bb9_2548 := (fun | true=>bs7_1828 | false=>bs7_1829)
theorem sbb9_2549 : Supported 7 bb9_2549 := ⟨⟨(fun | true=>bs7_1848 | false=>bs7_1849),(fun | true=>bs7_1918 | false=>bs7_1919)⟩,(fun | true=>bs7_1726 | false=>bs7_1727)⟩
theorem sbb9_2556 : Supported 7 bb9_2556 := (fun | true=>bs7_1586 | false=>bs7_1587)
theorem sbb9_2557 : Supported 7 bb9_2557 := ⟨⟨(fun | true=>bs7_1586 | false=>bs7_1587),(fun | true=>bs7_1714 | false=>bs7_1715)⟩,(fun | true=>bs7_1714 | false=>bs7_1715)⟩

end
end KiwiLean.S0047.BaseCert
