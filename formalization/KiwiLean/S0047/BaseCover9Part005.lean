import KiwiLean.S0047.BaseGeo9Part005
import KiwiLean.S0047.BaseSigned7_000
import KiwiLean.S0047.BaseSigned7_003
import KiwiLean.S0047.BaseSigned7_010
import KiwiLean.S0047.BaseSigned7_015
import KiwiLean.S0047.BaseSigned8_000
import KiwiLean.S0047.BaseSigned8_001
import KiwiLean.S0047.BaseSigned8_002
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_0720 : Supported 7 bb9_0720 := ⟨(fun | true=>bs7_0002 | false=>bs7_0003),⟨(fun | true=>bs7_0030 | false=>bs7_0031),(fun | true=>bs7_0374 | false=>bs7_0375)⟩⟩
theorem sbb9_0727 : Supported 7 bb9_0727 := ⟨⟨(fun | true=>bs8_0046 | false=>bs8_0047),(fun | true=>bs7_0004 | false=>bs7_0005)⟩,(fun | true=>bs7_0004 | false=>bs7_0005)⟩
theorem sbb9_0732 : Supported 7 bb9_0732 := (fun | true=>bs7_0032 | false=>bs7_0033)
theorem sbb9_0733 : Supported 7 bb9_0733 := ⟨(fun | true=>bs7_0032 | false=>bs7_0033),(fun | true=>bs7_0376 | false=>bs7_0377)⟩
theorem sbb9_0738 : Supported 7 bb9_0738 := ⟨(fun | true=>bs7_0002 | false=>bs7_0003),(fun | true=>bs7_0110 | false=>bs7_0111)⟩
theorem sbb9_0741 : Supported 7 bb9_0741 := ⟨⟨(fun | true=>bs8_0046 | false=>bs8_0047),(fun | true=>bs7_0032 | false=>bs7_0033)⟩,(fun | true=>bs7_0032 | false=>bs7_0033)⟩
theorem sbb9_0747 : Supported 7 bb9_0747 := ⟨(fun | true=>bs7_0110 | false=>bs7_0111),(fun | true=>bs7_0542 | false=>bs7_0543)⟩
theorem sbb9_0750 : Supported 7 bb9_0750 := ⟨(fun | true=>bs7_0112 | false=>bs7_0113),(fun | true=>bs7_0544 | false=>bs7_0545)⟩
theorem sbb9_0755 : Supported 7 bb9_0755 := True.intro
theorem sbb9_0758 : Supported 7 bb9_0758 := True.intro
theorem sbb9_0762 : Supported 7 bb9_0762 := ⟨(fun | true=>bs8_0006 | false=>bs8_0007),⟨(fun | true=>bs8_0008 | false=>bs8_0009),(fun | true=>bs8_0010 | false=>bs8_0011)⟩⟩
theorem sbb9_0767 : Supported 7 bb9_0767 := ⟨(fun | true=>bs8_0040 | false=>bs8_0041),⟨(fun | true=>bs8_0042 | false=>bs8_0043),(fun | true=>bs8_0044 | false=>bs8_0045)⟩⟩
theorem sbb9_0773 : Supported 7 bb9_0773 := ⟨(fun | true=>bs8_0078 | false=>bs8_0079),⟨(fun | true=>bs8_0080 | false=>bs8_0081),(fun | true=>bs7_0000 | false=>bs7_0001)⟩⟩
theorem sbb9_0778 : Supported 7 bb9_0778 := ⟨(fun | true=>bs8_0084 | false=>bs8_0085),⟨(fun | true=>bs8_0086 | false=>bs8_0087),(fun | true=>bs7_0000 | false=>bs7_0001)⟩⟩
theorem sbb9_0785 : Supported 7 bb9_0785 := ⟨(fun | true=>bs8_0040 | false=>bs8_0041),(fun | true=>bs8_0008 | false=>bs8_0009)⟩
theorem sbb9_0788 : Supported 7 bb9_0788 := ⟨(fun | true=>bs8_0078 | false=>bs8_0079),(fun | true=>bs8_0042 | false=>bs8_0043)⟩
theorem sbb9_0791 : Supported 7 bb9_0791 := ⟨⟨(fun | true=>bs8_0084 | false=>bs8_0085),(fun | true=>bs8_0080 | false=>bs8_0081)⟩,(fun | true=>bs8_0086 | false=>bs8_0087)⟩
theorem sbb9_0797 : Supported 7 bb9_0797 := ⟨True.intro,⟨True.intro,(fun | true=>bs7_0000 | false=>bs7_0001)⟩⟩
theorem sbb9_0803 : Supported 7 bb9_0803 := True.intro
theorem sbb9_0806 : Supported 7 bb9_0806 := True.intro
theorem sbb9_0807 : Supported 7 bb9_0807 := ⟨⟨(fun | true=>bs8_0070 | false=>bs8_0071),(fun | true=>bs8_0072 | false=>bs8_0073)⟩,(fun | true=>bs8_0082 | false=>bs8_0083)⟩
theorem sbb9_0812 : Supported 7 bb9_0812 := ⟨True.intro,(fun | true=>bs8_0082 | false=>bs8_0083)⟩
theorem sbb9_0819 : Supported 7 bb9_0819 := True.intro
theorem sbb9_0821 : Supported 7 bb9_0821 := True.intro
theorem sbb9_0822 : Supported 7 bb9_0822 := ⟨⟨(fun | true=>bs8_0004 | false=>bs8_0005),(fun | true=>bs8_0038 | false=>bs8_0039)⟩,(fun | true=>bs8_0038 | false=>bs8_0039)⟩
theorem sbb9_0828 : Supported 7 bb9_0828 := True.intro
theorem sbb9_0830 : Supported 7 bb9_0830 := True.intro
theorem sbb9_0832 : Supported 7 bb9_0832 := True.intro
theorem sbb9_0833 : Supported 7 bb9_0833 := ⟨⟨(fun | true=>bs8_0002 | false=>bs8_0003),(fun | true=>bs8_0036 | false=>bs8_0037)⟩,(fun | true=>bs8_0036 | false=>bs8_0037)⟩
theorem sbb9_0840 : Supported 7 bb9_0840 := True.intro
theorem sbb9_0841 : Supported 7 bb9_0841 := ⟨True.intro,⟨True.intro,(fun | true=>bs8_0076 | false=>bs8_0077)⟩⟩
theorem sbb9_0846 : Supported 7 bb9_0846 := True.intro
theorem sbb9_0848 : Supported 7 bb9_0848 := True.intro
theorem sbb9_0851 : Supported 7 bb9_0851 := True.intro
theorem sbb9_0853 : Supported 7 bb9_0853 := True.intro
theorem sbb9_0855 : Supported 7 bb9_0855 := True.intro

end
end KiwiLean.S0047.BaseCert
