import KiwiLean.S0047.BaseGeo9Part018
import KiwiLean.S0047.BaseSigned7_000
import KiwiLean.S0047.BaseSigned7_001
import KiwiLean.S0047.BaseSigned7_003
import KiwiLean.S0047.BaseSigned7_006
import KiwiLean.S0047.BaseSigned7_007
import KiwiLean.S0047.BaseSigned7_008
import KiwiLean.S0047.BaseSigned7_010
import KiwiLean.S0047.BaseSigned7_011
import KiwiLean.S0047.BaseSigned7_015
import KiwiLean.S0047.BaseSigned7_021
import KiwiLean.S0047.BaseSigned7_022
import KiwiLean.S0047.BaseSigned7_038
import KiwiLean.S0047.BaseSigned7_044
import KiwiLean.S0047.BaseSigned8_000
import KiwiLean.S0047.BaseSigned8_001
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_2562 : Supported 7 bb9_2562 := (fun | true=>bs7_1586 | false=>bs7_1587)
theorem sbb9_2563 : Supported 7 bb9_2563 := ⟨⟨(fun | true=>bs7_1372 | false=>bs7_1373),(fun | true=>bs7_0392 | false=>bs7_0393)⟩,(fun | true=>bs7_0570 | false=>bs7_0571)⟩
theorem sbb9_2572 : Supported 7 bb9_2572 := (fun | true=>bs7_0428 | false=>bs7_0429)
theorem sbb9_2574 : Supported 7 bb9_2574 := (fun | true=>bs7_0270 | false=>bs7_0271)
theorem sbb9_2575 : Supported 7 bb9_2575 := ⟨(fun | true=>bs7_0312 | false=>bs7_0313),⟨(fun | true=>bs7_0312 | false=>bs7_0313),(fun | true=>bs7_0428 | false=>bs7_0429)⟩⟩
theorem sbb9_2581 : Supported 7 bb9_2581 := ⟨(fun | true=>bs7_0812 | false=>bs7_0813),(fun | true=>bs7_0566 | false=>bs7_0567)⟩
theorem sbb9_2584 : Supported 7 bb9_2584 := ⟨(fun | true=>bs7_0770 | false=>bs7_0771),(fun | true=>bs7_0566 | false=>bs7_0567)⟩
theorem sbb9_2589 : Supported 7 bb9_2589 := ⟨True.intro,True.intro⟩
theorem sbb9_2593 : Supported 7 bb9_2593 := (fun | true=>bs7_0132 | false=>bs7_0133)
theorem sbb9_2595 : Supported 7 bb9_2595 := ⟨(fun | true=>bs7_0546 | false=>bs7_0547),(fun | true=>bs7_0398 | false=>bs7_0399)⟩
theorem sbb9_2599 : Supported 7 bb9_2599 := ⟨(fun | true=>bs7_0550 | false=>bs7_0551),(fun | true=>bs7_0400 | false=>bs7_0401)⟩
theorem sbb9_2603 : Supported 7 bb9_2603 := ⟨⟨(fun | true=>bs7_0232 | false=>bs7_0233),(fun | true=>bs7_0378 | false=>bs7_0379)⟩,(fun | true=>bs7_0216 | false=>bs7_0217)⟩
theorem sbb9_2608 : Supported 7 bb9_2608 := (fun | true=>bs7_0216 | false=>bs7_0217)
theorem sbb9_2610 : Supported 7 bb9_2610 := True.intro
theorem sbb9_2617 : Supported 7 bb9_2617 := True.intro
theorem sbb9_2618 : Supported 7 bb9_2618 := ⟨⟨(fun | true=>bs8_0012 | false=>bs8_0013),(fun | true=>bs8_0048 | false=>bs8_0049)⟩,(fun | true=>bs8_0048 | false=>bs8_0049)⟩
theorem sbb9_2623 : Supported 7 bb9_2623 := (fun | true=>bs7_0006 | false=>bs7_0007)
theorem sbb9_2625 : Supported 7 bb9_2625 := ⟨True.intro,⟨True.intro,(fun | true=>bs7_0006 | false=>bs7_0007)⟩⟩
theorem sbb9_2630 : Supported 7 bb9_2630 := (fun | true=>bs7_0034 | false=>bs7_0035)
theorem sbb9_2631 : Supported 7 bb9_2631 := ⟨True.intro,(fun | true=>bs7_0006 | false=>bs7_0007)⟩
theorem sbb9_2635 : Supported 7 bb9_2635 := ⟨⟨True.intro,(fun | true=>bs7_0034 | false=>bs7_0035)⟩,(fun | true=>bs7_0034 | false=>bs7_0035)⟩
theorem sbb9_2640 : Supported 7 bb9_2640 := ⟨True.intro,⟨True.intro,(fun | true=>bs7_0054 | false=>bs7_0055)⟩⟩
theorem sbb9_2646 : Supported 7 bb9_2646 := True.intro
theorem sbb9_2651 : Supported 7 bb9_2651 := ⟨⟨(fun | true=>bs8_0014 | false=>bs8_0015),(fun | true=>bs8_0050 | false=>bs8_0051)⟩,(fun | true=>bs7_0008 | false=>bs7_0009)⟩
theorem sbb9_2656 : Supported 7 bb9_2656 := ⟨⟨(fun | true=>bs8_0016 | false=>bs8_0017),(fun | true=>bs8_0052 | false=>bs8_0053)⟩,(fun | true=>bs7_0010 | false=>bs7_0011)⟩
theorem sbb9_2661 : Supported 7 bb9_2661 := ⟨⟨(fun | true=>bs8_0016 | false=>bs8_0017),(fun | true=>bs8_0052 | false=>bs8_0053)⟩,(fun | true=>bs7_0010 | false=>bs7_0011)⟩
theorem sbb9_2667 : Supported 7 bb9_2667 := ⟨⟨(fun | true=>bs8_0052 | false=>bs8_0053),(fun | true=>bs7_0010 | false=>bs7_0011)⟩,(fun | true=>bs7_0036 | false=>bs7_0037)⟩
theorem sbb9_2672 : Supported 7 bb9_2672 := (fun | true=>bs7_0010 | false=>bs7_0011)
theorem sbb9_2676 : Supported 7 bb9_2676 := ⟨⟨(fun | true=>bs7_0008 | false=>bs7_0009),(fun | true=>bs7_0010 | false=>bs7_0011)⟩,(fun | true=>bs7_0010 | false=>bs7_0011)⟩
theorem sbb9_2681 : Supported 7 bb9_2681 := ⟨(fun | true=>bs7_0036 | false=>bs7_0037),(fun | true=>bs7_0130 | false=>bs7_0131)⟩
theorem sbb9_2684 : Supported 7 bb9_2684 := ⟨⟨(fun | true=>bs7_0010 | false=>bs7_0011),(fun | true=>bs7_0036 | false=>bs7_0037)⟩,(fun | true=>bs7_0036 | false=>bs7_0037)⟩
theorem sbb9_2690 : Supported 7 bb9_2690 := ⟨⟨(fun | true=>bs7_0010 | false=>bs7_0011),(fun | true=>bs7_0036 | false=>bs7_0037)⟩,(fun | true=>bs7_0036 | false=>bs7_0037)⟩
theorem sbb9_2695 : Supported 7 bb9_2695 := (fun | true=>bs7_0036 | false=>bs7_0037)
theorem sbb9_2701 : Supported 7 bb9_2701 := True.intro
theorem sbb9_2707 : Supported 7 bb9_2707 := ⟨(fun | true=>bs8_0034 | false=>bs8_0035),(fun | true=>bs8_0068 | false=>bs8_0069)⟩
theorem sbb9_2710 : Supported 7 bb9_2710 := ⟨(fun | true=>bs7_0024 | false=>bs7_0025),(fun | true=>bs7_0026 | false=>bs7_0027)⟩

end
end KiwiLean.S0047.BaseCert
