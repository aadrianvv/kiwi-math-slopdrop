import KiwiLean.S0047.BaseGeo8Part005
import KiwiLean.S0047.BaseSigned6_000
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_003
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_005
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_008
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.BaseSigned6_011
import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.BaseSigned6_013
import KiwiLean.S0047.BaseSigned6_014
import KiwiLean.S0047.BaseSigned7_000
import KiwiLean.S0047.BaseSigned7_001
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb8_0726 : Supported 6 bb8_0726 := ⟨(fun | true=>bs6_0190 | false=>bs6_0191),⟨(fun | true=>bs6_0190 | false=>bs6_0191),(fun | true=>bs6_0381 | false=>bs6_0382)⟩⟩
theorem sbb8_0733 : Supported 6 bb8_0733 := ⟨(fun | true=>bs6_0383 | false=>bs6_0384),(fun | true=>bs6_0486 | false=>bs6_0487)⟩
theorem sbb8_0736 : Supported 6 bb8_0736 := ⟨(fun | true=>bs6_0381 | false=>bs6_0382),(fun | true=>bs6_0182 | false=>bs6_0183)⟩
theorem sbb8_0739 : Supported 6 bb8_0739 := ⟨(fun | true=>bs6_0488 | false=>bs6_0489),⟨(fun | true=>bs6_0192 | false=>bs6_0193),(fun | true=>bs6_0182 | false=>bs6_0183)⟩⟩
theorem sbb8_0748 : Supported 6 bb8_0748 := (fun | true=>bs6_0413 | false=>bs6_0414)
theorem sbb8_0750 : Supported 6 bb8_0750 := (fun | true=>bs6_0200 | false=>bs6_0201)
theorem sbb8_0751 : Supported 6 bb8_0751 := ⟨⟨(fun | true=>bs6_0200 | false=>bs6_0201),(fun | true=>bs6_0401 | false=>bs6_0402)⟩,(fun | true=>bs6_0474 | false=>bs6_0475)⟩
theorem sbb8_0756 : Supported 6 bb8_0756 := ⟨⟨(fun | true=>bs6_0200 | false=>bs6_0201),(fun | true=>bs6_0508 | false=>bs6_0509)⟩,(fun | true=>bs6_0490 | false=>bs6_0491)⟩
theorem sbb8_0762 : Supported 6 bb8_0762 := ⟨⟨(fun | true=>bs6_0401 | false=>bs6_0402),(fun | true=>bs6_0508 | false=>bs6_0509)⟩,(fun | true=>bs6_0508 | false=>bs6_0509)⟩
theorem sbb8_0767 : Supported 6 bb8_0767 := (fun | true=>bs6_0525 | false=>bs6_0526)
theorem sbb8_0769 : Supported 6 bb8_0769 := (fun | true=>bs6_0504 | false=>bs6_0505)
theorem sbb8_0771 : Supported 6 bb8_0771 := ⟨⟨(fun | true=>bs6_0182 | false=>bs6_0183),(fun | true=>bs6_0460 | false=>bs6_0461)⟩,(fun | true=>bs6_0134 | false=>bs6_0135)⟩
theorem sbb8_0776 : Supported 6 bb8_0776 := (fun | true=>bs6_0287 | false=>bs6_0288)
theorem sbb8_0781 : Supported 6 bb8_0781 := ⟨(fun | true=>bs6_0062 | false=>bs6_0063),⟨(fun | true=>bs6_0271 | false=>bs6_0272),(fun | true=>bs6_0132 | false=>bs6_0133)⟩⟩
theorem sbb8_0788 : Supported 6 bb8_0788 := (fun | true=>bs6_0086 | false=>bs6_0087)
theorem sbb8_0789 : Supported 6 bb8_0789 := ⟨⟨(fun | true=>bs6_0086 | false=>bs6_0087),(fun | true=>bs6_0058 | false=>bs6_0059)⟩,(fun | true=>bs6_0102 | false=>bs6_0103)⟩
theorem sbb8_0797 : Supported 6 bb8_0797 := ⟨(fun | true=>bs7_0024 | false=>bs7_0025),(fun | true=>bs7_0026 | false=>bs7_0027)⟩
theorem sbb8_0800 : Supported 6 bb8_0800 := ⟨(fun | true=>bs6_0016 | false=>bs6_0017),(fun | true=>bs7_0048 | false=>bs7_0049)⟩
theorem sbb8_0804 : Supported 6 bb8_0804 := ⟨(fun | true=>bs6_0032 | false=>bs6_0033),⟨(fun | true=>bs6_0034 | false=>bs6_0035),(fun | true=>bs6_0036 | false=>bs6_0037)⟩⟩
theorem sbb8_0809 : Supported 6 bb8_0809 := (fun | true=>bs6_0034 | false=>bs6_0035)
theorem sbb8_0811 : Supported 6 bb8_0811 := ⟨(fun | true=>bs6_0032 | false=>bs6_0033),⟨(fun | true=>bs6_0034 | false=>bs6_0035),(fun | true=>bs6_0036 | false=>bs6_0037)⟩⟩
theorem sbb8_0816 : Supported 6 bb8_0816 := (fun | true=>bs6_0034 | false=>bs6_0035)
theorem sbb8_0818 : Supported 6 bb8_0818 := (fun | true=>bs6_0281 | false=>bs6_0282)
theorem sbb8_0820 : Supported 6 bb8_0820 := ⟨⟨(fun | true=>bs6_0090 | false=>bs6_0091),(fun | true=>bs6_0180 | false=>bs6_0181)⟩,(fun | true=>bs6_0188 | false=>bs6_0189)⟩
theorem sbb8_0825 : Supported 6 bb8_0825 := ⟨⟨(fun | true=>bs6_0032 | false=>bs6_0033),(fun | true=>bs6_0100 | false=>bs6_0101)⟩,(fun | true=>bs6_0162 | false=>bs6_0163)⟩
theorem sbb8_0835 : Supported 6 bb8_0835 := ⟨(fun | true=>bs7_0018 | false=>bs7_0019),⟨(fun | true=>bs7_0020 | false=>bs7_0021),(fun | true=>bs7_0022 | false=>bs7_0023)⟩⟩
theorem sbb8_0841 : Supported 6 bb8_0841 := ⟨(fun | true=>bs6_0010 | false=>bs6_0011),⟨(fun | true=>bs6_0012 | false=>bs6_0013),(fun | true=>bs6_0014 | false=>bs6_0015)⟩⟩
theorem sbb8_0846 : Supported 6 bb8_0846 := ⟨(fun | true=>bs6_0026 | false=>bs6_0027),(fun | true=>bs6_0012 | false=>bs6_0013)⟩
theorem sbb8_0850 : Supported 6 bb8_0850 := ⟨⟨(fun | true=>bs6_0026 | false=>bs6_0027),(fun | true=>bs6_0012 | false=>bs6_0013)⟩,(fun | true=>bs6_0010 | false=>bs6_0011)⟩
theorem sbb8_0855 : Supported 6 bb8_0855 := (fun | true=>bs6_0010 | false=>bs6_0011)
theorem sbb8_0858 : Supported 6 bb8_0858 := ⟨(fun | true=>bs6_0010 | false=>bs6_0011),(fun | true=>bs6_0026 | false=>bs6_0027)⟩
theorem sbb8_0861 : Supported 6 bb8_0861 := ⟨(fun | true=>bs6_0108 | false=>bs6_0109),(fun | true=>bs6_0094 | false=>bs6_0095)⟩
theorem sbb8_0864 : Supported 6 bb8_0864 := ⟨⟨(fun | true=>bs6_0026 | false=>bs6_0027),(fun | true=>bs6_0040 | false=>bs6_0041)⟩,(fun | true=>bs6_0040 | false=>bs6_0041)⟩
theorem sbb8_0869 : Supported 6 bb8_0869 := ⟨⟨(fun | true=>bs6_0098 | false=>bs6_0099),(fun | true=>bs6_0269 | false=>bs6_0270)⟩,(fun | true=>bs6_0080 | false=>bs6_0081)⟩
theorem sbb8_0876 : Supported 6 bb8_0876 := (fun | true=>bs6_0152 | false=>bs6_0153)
theorem sbb8_0880 : Supported 6 bb8_0880 := ⟨(fun | true=>bs7_0014 | false=>bs7_0015),(fun | true=>bs7_0016 | false=>bs7_0017)⟩

end
end KiwiLean.S0047.BaseCert
