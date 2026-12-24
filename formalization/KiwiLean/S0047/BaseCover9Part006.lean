import KiwiLean.S0047.BaseGeo9Part006
import KiwiLean.S0047.BaseSigned7_000
import KiwiLean.S0047.BaseSigned7_001
import KiwiLean.S0047.BaseSigned7_003
import KiwiLean.S0047.BaseSigned7_005
import KiwiLean.S0047.BaseSigned7_006
import KiwiLean.S0047.BaseSigned7_008
import KiwiLean.S0047.BaseSigned7_010
import KiwiLean.S0047.BaseSigned7_011
import KiwiLean.S0047.BaseSigned7_012
import KiwiLean.S0047.BaseSigned7_015
import KiwiLean.S0047.BaseSigned7_016
import KiwiLean.S0047.BaseSigned7_022
import KiwiLean.S0047.BaseSigned8_000
import KiwiLean.S0047.BaseSigned8_001
import KiwiLean.S0047.BaseSigned8_002
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_0856 : Supported 7 bb9_0856 := ⟨⟨True.intro,(fun | true=>bs8_0000 | false=>bs8_0001)⟩,(fun | true=>bs8_0000 | false=>bs8_0001)⟩
theorem sbb9_0861 : Supported 7 bb9_0861 := True.intro
theorem sbb9_0864 : Supported 7 bb9_0864 := ⟨True.intro,⟨(fun | true=>bs7_0806 | false=>bs7_0807),(fun | true=>bs7_0394 | false=>bs7_0395)⟩⟩
theorem sbb9_0871 : Supported 7 bb9_0871 := ⟨True.intro,(fun | true=>bs7_0228 | false=>bs7_0229)⟩
theorem sbb9_0874 : Supported 7 bb9_0874 := ⟨(fun | true=>bs7_0126 | false=>bs7_0127),True.intro⟩
theorem sbb9_0878 : Supported 7 bb9_0878 := True.intro
theorem sbb9_0880 : Supported 7 bb9_0880 := ⟨⟨True.intro,(fun | true=>bs7_0028 | false=>bs7_0029)⟩,True.intro⟩
theorem sbb9_0886 : Supported 7 bb9_0886 := True.intro
theorem sbb9_0888 : Supported 7 bb9_0888 := ⟨True.intro,⟨True.intro,(fun | true=>bs7_0110 | false=>bs7_0111)⟩⟩
theorem sbb9_0893 : Supported 7 bb9_0893 := True.intro
theorem sbb9_0896 : Supported 7 bb9_0896 := True.intro
theorem sbb9_0898 : Supported 7 bb9_0898 := (fun | true=>bs7_0574 | false=>bs7_0575)
theorem sbb9_0900 : Supported 7 bb9_0900 := ⟨(fun | true=>bs7_0142 | false=>bs7_0143),⟨True.intro,(fun | true=>bs7_0052 | false=>bs7_0053)⟩⟩
theorem sbb9_0905 : Supported 7 bb9_0905 := (fun | true=>bs7_0068 | false=>bs7_0069)
theorem sbb9_0908 : Supported 7 bb9_0908 := True.intro
theorem sbb9_0909 : Supported 7 bb9_0909 := ⟨⟨(fun | true=>bs7_0240 | false=>bs7_0241),(fun | true=>bs7_0404 | false=>bs7_0405)⟩,(fun | true=>bs7_0574 | false=>bs7_0575)⟩
theorem sbb9_0915 : Supported 7 bb9_0915 := True.intro
theorem sbb9_0916 : Supported 7 bb9_0916 := ⟨⟨True.intro,(fun | true=>bs7_0444 | false=>bs7_0445)⟩,(fun | true=>bs7_0316 | false=>bs7_0317)⟩
theorem sbb9_0927 : Supported 7 bb9_0927 := ⟨(fun | true=>bs7_0426 | false=>bs7_0427),(fun | true=>bs7_0228 | false=>bs7_0229)⟩
theorem sbb9_0931 : Supported 7 bb9_0931 := ⟨(fun | true=>bs7_0212 | false=>bs7_0213),(fun | true=>bs7_0376 | false=>bs7_0377)⟩
theorem sbb9_0934 : Supported 7 bb9_0934 := ⟨(fun | true=>bs7_0240 | false=>bs7_0241),(fun | true=>bs7_0602 | false=>bs7_0603)⟩
theorem sbb9_0940 : Supported 7 bb9_0940 := ⟨(fun | true=>bs8_0036 | false=>bs8_0037),(fun | true=>bs8_0040 | false=>bs8_0041)⟩
theorem sbb9_0944 : Supported 7 bb9_0944 := ⟨(fun | true=>bs8_0084 | false=>bs8_0085),(fun | true=>bs8_0080 | false=>bs8_0081)⟩
theorem sbb9_0947 : Supported 7 bb9_0947 := ⟨(fun | true=>bs8_0088 | false=>bs8_0089),(fun | true=>bs7_0000 | false=>bs7_0001)⟩
theorem sbb9_0951 : Supported 7 bb9_0951 := ⟨(fun | true=>bs7_0000 | false=>bs7_0001),(fun | true=>bs8_0046 | false=>bs8_0047)⟩
theorem sbb9_0954 : Supported 7 bb9_0954 := ⟨⟨(fun | true=>bs7_0028 | false=>bs7_0029),(fun | true=>bs7_0004 | false=>bs7_0005)⟩,(fun | true=>bs7_0004 | false=>bs7_0005)⟩
theorem sbb9_0960 : Supported 7 bb9_0960 := ⟨⟨(fun | true=>bs7_0000 | false=>bs7_0001),(fun | true=>bs7_0004 | false=>bs7_0005)⟩,(fun | true=>bs7_0030 | false=>bs7_0031)⟩
theorem sbb9_0965 : Supported 7 bb9_0965 := (fun | true=>bs7_0002 | false=>bs7_0003)
theorem sbb9_0968 : Supported 7 bb9_0968 := ⟨(fun | true=>bs7_0594 | false=>bs7_0595),(fun | true=>bs7_0394 | false=>bs7_0395)⟩
theorem sbb9_0972 : Supported 7 bb9_0972 := ⟨(fun | true=>bs7_0376 | false=>bs7_0377),(fun | true=>bs7_0544 | false=>bs7_0545)⟩
theorem sbb9_0975 : Supported 7 bb9_0975 := ⟨(fun | true=>bs7_0404 | false=>bs7_0405),(fun | true=>bs7_0820 | false=>bs7_0821)⟩
theorem sbb9_0981 : Supported 7 bb9_0981 := ⟨(fun | true=>bs8_0076 | false=>bs8_0077),(fun | true=>bs8_0080 | false=>bs8_0081)⟩
theorem sbb9_0984 : Supported 7 bb9_0984 := ⟨⟨(fun | true=>bs8_0088 | false=>bs8_0089),(fun | true=>bs7_0000 | false=>bs7_0001)⟩,(fun | true=>bs7_0000 | false=>bs7_0001)⟩
theorem sbb9_0989 : Supported 7 bb9_0989 := ⟨⟨(fun | true=>bs7_0028 | false=>bs7_0029),(fun | true=>bs7_0004 | false=>bs7_0005)⟩,(fun | true=>bs7_0004 | false=>bs7_0005)⟩
theorem sbb9_0995 : Supported 7 bb9_0995 := ⟨⟨(fun | true=>bs7_0028 | false=>bs7_0029),(fun | true=>bs7_0032 | false=>bs7_0033)⟩,(fun | true=>bs7_0110 | false=>bs7_0111)⟩
theorem sbb9_1000 : Supported 7 bb9_1000 := (fun | true=>bs7_0030 | false=>bs7_0031)

end
end KiwiLean.S0047.BaseCert
