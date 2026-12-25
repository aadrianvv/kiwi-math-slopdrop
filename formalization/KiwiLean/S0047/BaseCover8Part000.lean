import KiwiLean.S0047.BaseGeo8Part000
import KiwiLean.S0047.BaseSigned6_009
import KiwiLean.S0047.BaseSigned6_011
import KiwiLean.S0047.BaseSigned6_014
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.BaseSigned6_018
import KiwiLean.S0047.BaseSigned6_019
import KiwiLean.S0047.BaseSigned6_020
import KiwiLean.S0047.BaseSigned6_021
import KiwiLean.S0047.BaseSigned6_022
import KiwiLean.S0047.BaseSigned6_023
import KiwiLean.S0047.BaseSigned6_024
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb8_0009 : Supported 6 bb8_0009 := (fun | true=>bs6_0680 | false=>bs6_0681)
theorem sbb8_0010 : Supported 6 bb8_0010 := ⟨(fun | true=>bs6_0731 | false=>bs6_0732),⟨(fun | true=>bs6_0618 | false=>bs6_0619),(fun | true=>bs6_0777 | false=>bs6_0778)⟩⟩
theorem sbb8_0016 : Supported 6 bb8_0016 := ⟨(fun | true=>bs6_0680 | false=>bs6_0681),⟨(fun | true=>bs6_0680 | false=>bs6_0681),(fun | true=>bs6_0685 | false=>bs6_0686)⟩⟩
theorem sbb8_0021 : Supported 6 bb8_0021 := ⟨(fun | true=>bs6_0812 | false=>bs6_0813),(fun | true=>bs6_0801 | false=>bs6_0802)⟩
theorem sbb8_0024 : Supported 6 bb8_0024 := ⟨(fun | true=>bs6_0683 | false=>bs6_0684),(fun | true=>bs6_0614 | false=>bs6_0615)⟩
theorem sbb8_0030 : Supported 6 bb8_0030 := (fun | true=>bs6_0731 | false=>bs6_0732)
theorem sbb8_0031 : Supported 6 bb8_0031 := ⟨(fun | true=>bs6_0731 | false=>bs6_0732),⟨(fun | true=>bs6_0731 | false=>bs6_0732),(fun | true=>bs6_0807 | false=>bs6_0808)⟩⟩
theorem sbb8_0037 : Supported 6 bb8_0037 := ⟨(fun | true=>bs6_0820 | false=>bs6_0821),⟨(fun | true=>bs6_0831 | false=>bs6_0832),(fun | true=>bs6_0820 | false=>bs6_0821)⟩⟩
theorem sbb8_0043 : Supported 6 bb8_0043 := ⟨(fun | true=>bs6_0820 | false=>bs6_0821),(fun | true=>bs6_0827 | false=>bs6_0828)⟩
theorem sbb8_0046 : Supported 6 bb8_0046 := ⟨⟨(fun | true=>bs6_0820 | false=>bs6_0821),(fun | true=>bs6_0827 | false=>bs6_0828)⟩,(fun | true=>bs6_0831 | false=>bs6_0832)⟩
theorem sbb8_0053 : Supported 6 bb8_0053 := ⟨(fun | true=>bs6_0731 | false=>bs6_0732),(fun | true=>bs6_0807 | false=>bs6_0808)⟩
theorem sbb8_0056 : Supported 6 bb8_0056 := ⟨(fun | true=>bs6_0785 | false=>bs6_0786),(fun | true=>bs6_0777 | false=>bs6_0778)⟩
theorem sbb8_0059 : Supported 6 bb8_0059 := ⟨⟨(fun | true=>bs6_0745 | false=>bs6_0746),(fun | true=>bs6_0738 | false=>bs6_0739)⟩,(fun | true=>bs6_0812 | false=>bs6_0813)⟩
theorem sbb8_0066 : Supported 6 bb8_0066 := ⟨(fun | true=>bs6_0622 | false=>bs6_0623),(fun | true=>bs6_0541 | false=>bs6_0542)⟩
theorem sbb8_0069 : Supported 6 bb8_0069 := ⟨(fun | true=>bs6_0544 | false=>bs6_0545),(fun | true=>bs6_0532 | false=>bs6_0533)⟩
theorem sbb8_0072 : Supported 6 bb8_0072 := ⟨(fun | true=>bs6_0783 | false=>bs6_0784),(fun | true=>bs6_0773 | false=>bs6_0774)⟩
theorem sbb8_0076 : Supported 6 bb8_0076 := ⟨⟨(fun | true=>bs6_0541 | false=>bs6_0542),(fun | true=>bs6_0422 | false=>bs6_0423)⟩,(fun | true=>bs6_0339 | false=>bs6_0340)⟩
theorem sbb8_0081 : Supported 6 bb8_0081 := (fun | true=>bs6_0701 | false=>bs6_0702)
theorem sbb8_0084 : Supported 6 bb8_0084 := (fun | true=>bs6_0844 | false=>bs6_0845)
theorem sbb8_0087 : Supported 6 bb8_0087 := (fun | true=>bs6_0863 | false=>bs6_0864)
theorem sbb8_0088 : Supported 6 bb8_0088 := ⟨⟨(fun | true=>bs6_0865 | false=>bs6_0866),(fun | true=>bs6_0863 | false=>bs6_0864)⟩,(fun | true=>bs6_0865 | false=>bs6_0866)⟩
theorem sbb8_0093 : Supported 6 bb8_0093 := (fun | true=>bs6_0863 | false=>bs6_0864)
theorem sbb8_0099 : Supported 6 bb8_0099 := (fun | true=>bs6_0837 | false=>bs6_0838)
theorem sbb8_0100 : Supported 6 bb8_0100 := ⟨(fun | true=>bs6_0837 | false=>bs6_0838),⟨(fun | true=>bs6_0852 | false=>bs6_0853),(fun | true=>bs6_0837 | false=>bs6_0838)⟩⟩
theorem sbb8_0105 : Supported 6 bb8_0105 := ⟨⟨(fun | true=>bs6_0840 | false=>bs6_0841),(fun | true=>bs6_0858 | false=>bs6_0859)⟩,(fun | true=>bs6_0842 | false=>bs6_0843)⟩
theorem sbb8_0111 : Supported 6 bb8_0111 := ⟨(fun | true=>bs6_0837 | false=>bs6_0838),⟨(fun | true=>bs6_0850 | false=>bs6_0851),(fun | true=>bs6_0861 | false=>bs6_0862)⟩⟩
theorem sbb8_0119 : Supported 6 bb8_0119 := ⟨(fun | true=>bs6_0861 | false=>bs6_0862),(fun | true=>bs6_0850 | false=>bs6_0851)⟩
theorem sbb8_0122 : Supported 6 bb8_0122 := ⟨(fun | true=>bs6_0850 | false=>bs6_0851),(fun | true=>bs6_0861 | false=>bs6_0862)⟩
theorem sbb8_0125 : Supported 6 bb8_0125 := (fun | true=>bs6_0850 | false=>bs6_0851)
theorem sbb8_0126 : Supported 6 bb8_0126 := (fun | true=>bs6_0858 | false=>bs6_0859)
theorem sbb8_0131 : Supported 6 bb8_0131 := (fun | true=>bs6_0795 | false=>bs6_0796)
theorem sbb8_0132 : Supported 6 bb8_0132 := ⟨(fun | true=>bs6_0795 | false=>bs6_0796),⟨(fun | true=>bs6_0795 | false=>bs6_0796),(fun | true=>bs6_0835 | false=>bs6_0836)⟩⟩
theorem sbb8_0138 : Supported 6 bb8_0138 := ⟨(fun | true=>bs6_0818 | false=>bs6_0819),(fun | true=>bs6_0835 | false=>bs6_0836)⟩
theorem sbb8_0141 : Supported 6 bb8_0141 := ⟨(fun | true=>bs6_0848 | false=>bs6_0849),(fun | true=>bs6_0856 | false=>bs6_0857)⟩
theorem sbb8_0146 : Supported 6 bb8_0146 := ⟨(fun | true=>bs6_0701 | false=>bs6_0702),(fun | true=>bs6_0755 | false=>bs6_0756)⟩
theorem sbb8_0149 : Supported 6 bb8_0149 := ⟨(fun | true=>bs6_0846 | false=>bs6_0847),(fun | true=>bs6_0816 | false=>bs6_0817)⟩

end
end KiwiLean.S0047.BaseCert
