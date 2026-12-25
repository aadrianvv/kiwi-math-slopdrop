import KiwiLean.S0047.BaseGeo8Part006
import KiwiLean.S0047.BaseSigned6_000
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_003
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_005
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.BaseSigned6_019
import KiwiLean.S0047.BaseSigned6_020
import KiwiLean.S0047.BaseSigned6_021
import KiwiLean.S0047.BaseSigned7_000
import KiwiLean.S0047.BaseSigned7_001
import KiwiLean.S0047.BaseSigned7_003
import KiwiLean.S0047.BaseSigned7_005
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb8_0883 : Supported 6 bb8_0883 := ⟨(fun | true=>bs6_0006 | false=>bs6_0007),(fun | true=>bs6_0008 | false=>bs6_0009)⟩
theorem sbb8_0886 : Supported 6 bb8_0886 := ⟨(fun | true=>bs6_0006 | false=>bs6_0007),(fun | true=>bs6_0022 | false=>bs6_0023)⟩
theorem sbb8_0889 : Supported 6 bb8_0889 := (fun | true=>bs6_0006 | false=>bs6_0007)
theorem sbb8_0894 : Supported 6 bb8_0894 := ⟨True.intro,(fun | true=>bs7_0000 | false=>bs7_0001)⟩
theorem sbb8_0897 : Supported 6 bb8_0897 := ⟨(fun | true=>bs7_0002 | false=>bs7_0003),(fun | true=>bs7_0004 | false=>bs7_0005)⟩
theorem sbb8_0901 : Supported 6 bb8_0901 := ⟨(fun | true=>bs7_0028 | false=>bs7_0029),⟨(fun | true=>bs7_0030 | false=>bs7_0031),(fun | true=>bs7_0032 | false=>bs7_0033)⟩⟩
theorem sbb8_0906 : Supported 6 bb8_0906 := ⟨(fun | true=>bs7_0050 | false=>bs7_0051),(fun | true=>bs6_0000 | false=>bs6_0001)⟩
theorem sbb8_0911 : Supported 6 bb8_0911 := ⟨(fun | true=>bs7_0006 | false=>bs7_0007),(fun | true=>bs7_0008 | false=>bs7_0009)⟩
theorem sbb8_0914 : Supported 6 bb8_0914 := ⟨(fun | true=>bs7_0010 | false=>bs7_0011),(fun | true=>bs7_0012 | false=>bs7_0013)⟩
theorem sbb8_0918 : Supported 6 bb8_0918 := ⟨(fun | true=>bs6_0000 | false=>bs6_0001),⟨(fun | true=>bs6_0002 | false=>bs6_0003),(fun | true=>bs6_0004 | false=>bs6_0005)⟩⟩
theorem sbb8_0923 : Supported 6 bb8_0923 := (fun | true=>bs6_0002 | false=>bs6_0003)
theorem sbb8_0927 : Supported 6 bb8_0927 := ⟨(fun | true=>bs7_0108 | false=>bs7_0109),(fun | true=>bs7_0110 | false=>bs7_0111)⟩
theorem sbb8_0930 : Supported 6 bb8_0930 := ⟨(fun | true=>bs6_0000 | false=>bs6_0001),(fun | true=>bs6_0002 | false=>bs6_0003)⟩
theorem sbb8_0933 : Supported 6 bb8_0933 := ⟨⟨(fun | true=>bs7_0208 | false=>bs7_0209),(fun | true=>bs6_0000 | false=>bs6_0001)⟩,(fun | true=>bs6_0018 | false=>bs6_0019)⟩
theorem sbb8_0938 : Supported 6 bb8_0938 := (fun | true=>bs6_0000 | false=>bs6_0001)
theorem sbb8_0941 : Supported 6 bb8_0941 := ⟨(fun | true=>bs6_0379 | false=>bs6_0380),(fun | true=>bs6_0048 | false=>bs6_0049)⟩
theorem sbb8_0945 : Supported 6 bb8_0945 := ⟨(fun | true=>bs6_0279 | false=>bs6_0280),(fun | true=>bs6_0464 | false=>bs6_0465)⟩
theorem sbb8_0948 : Supported 6 bb8_0948 := ⟨(fun | true=>bs6_0466 | false=>bs6_0467),(fun | true=>bs6_0464 | false=>bs6_0465)⟩
theorem sbb8_0954 : Supported 6 bb8_0954 := ⟨(fun | true=>bs6_0000 | false=>bs6_0001),(fun | true=>bs6_0074 | false=>bs6_0075)⟩
theorem sbb8_0957 : Supported 6 bb8_0957 := ⟨(fun | true=>bs6_0074 | false=>bs6_0075),(fun | true=>bs6_0154 | false=>bs6_0155)⟩
theorem sbb8_0962 : Supported 6 bb8_0962 := ⟨⟨(fun | true=>bs6_0078 | false=>bs6_0079),(fun | true=>bs6_0028 | false=>bs6_0029)⟩,(fun | true=>bs6_0026 | false=>bs6_0027)⟩
theorem sbb8_0967 : Supported 6 bb8_0967 := (fun | true=>bs6_0096 | false=>bs6_0097)
theorem sbb8_0968 : Supported 6 bb8_0968 := (fun | true=>bs6_0026 | false=>bs6_0027)
theorem sbb8_0969 : Supported 6 bb8_0969 := ⟨⟨(fun | true=>bs6_0452 | false=>bs6_0453),(fun | true=>bs6_0152 | false=>bs6_0153)⟩,(fun | true=>bs6_0080 | false=>bs6_0081)⟩
theorem sbb8_0981 : Supported 6 bb8_0981 := ⟨(fun | true=>bs6_0168 | false=>bs6_0169),(fun | true=>bs6_0164 | false=>bs6_0165)⟩
theorem sbb8_0984 : Supported 6 bb8_0984 := ⟨(fun | true=>bs6_0168 | false=>bs6_0169),⟨(fun | true=>bs6_0166 | false=>bs6_0167),(fun | true=>bs6_0560 | false=>bs6_0561)⟩⟩
theorem sbb8_0990 : Supported 6 bb8_0990 := ⟨(fun | true=>bs6_0192 | false=>bs6_0193),⟨(fun | true=>bs6_0168 | false=>bs6_0169),(fun | true=>bs6_0190 | false=>bs6_0191)⟩⟩
theorem sbb8_0995 : Supported 6 bb8_0995 := ⟨(fun | true=>bs6_0695 | false=>bs6_0696),(fun | true=>bs6_0190 | false=>bs6_0191)⟩
theorem sbb8_0999 : Supported 6 bb8_0999 := (fun | true=>bs6_0787 | false=>bs6_0788)
theorem sbb8_1001 : Supported 6 bb8_1001 := ⟨⟨(fun | true=>bs6_0637 | false=>bs6_0638),(fun | true=>bs6_0699 | false=>bs6_0700)⟩,(fun | true=>bs6_0753 | false=>bs6_0754)⟩
theorem sbb8_1006 : Supported 6 bb8_1006 := (fun | true=>bs6_0560 | false=>bs6_0561)
theorem sbb8_1008 : Supported 6 bb8_1008 := (fun | true=>bs6_0383 | false=>bs6_0384)
theorem sbb8_1012 : Supported 6 bb8_1012 := (fun | true=>bs6_0104 | false=>bs6_0105)
theorem sbb8_1014 : Supported 6 bb8_1014 := ⟨(fun | true=>bs6_0190 | false=>bs6_0191),⟨(fun | true=>bs6_0120 | false=>bs6_0121),(fun | true=>bs6_0204 | false=>bs6_0205)⟩⟩
theorem sbb8_1019 : Supported 6 bb8_1019 := ⟨(fun | true=>bs6_0190 | false=>bs6_0191),(fun | true=>bs6_0204 | false=>bs6_0205)⟩
theorem sbb8_1023 : Supported 6 bb8_1023 := (fun | true=>bs6_0182 | false=>bs6_0183)

end
end KiwiLean.S0047.BaseCert
