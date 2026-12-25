import KiwiLean.S0047.BaseGeo8Part004
import KiwiLean.S0047.BaseSigned6_000
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_003
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_005
import KiwiLean.S0047.BaseSigned6_006
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_008
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.BaseSigned7_002
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb8_0584 : Supported 6 bb8_0584 := (fun | true=>bs6_0106 | false=>bs6_0107)
theorem sbb8_0586 : Supported 6 bb8_0586 := True.intro
theorem sbb8_0589 : Supported 6 bb8_0589 := (fun | true=>bs6_0152 | false=>bs6_0153)
theorem sbb8_0590 : Supported 6 bb8_0590 := ⟨True.intro,⟨True.intro,(fun | true=>bs6_0000 | false=>bs6_0001)⟩⟩
theorem sbb8_0595 : Supported 6 bb8_0595 := ⟨True.intro,⟨(fun | true=>bs6_0156 | false=>bs6_0157),(fun | true=>bs6_0004 | false=>bs6_0005)⟩⟩
theorem sbb8_0604 : Supported 6 bb8_0604 := ⟨True.intro,⟨True.intro,(fun | true=>bs6_0116 | false=>bs6_0117)⟩⟩
theorem sbb8_0610 : Supported 6 bb8_0610 := ⟨⟨True.intro,(fun | true=>bs6_0116 | false=>bs6_0117)⟩,(fun | true=>bs6_0194 | false=>bs6_0195)⟩
theorem sbb8_0615 : Supported 6 bb8_0615 := ⟨(fun | true=>bs6_0305 | false=>bs6_0306),(fun | true=>bs6_0226 | false=>bs6_0227)⟩
theorem sbb8_0619 : Supported 6 bb8_0619 := True.intro
theorem sbb8_0621 : Supported 6 bb8_0621 := ⟨True.intro,(fun | true=>bs6_0070 | false=>bs6_0071)⟩
theorem sbb8_0624 : Supported 6 bb8_0624 := ⟨⟨(fun | true=>bs6_0118 | false=>bs6_0119),(fun | true=>bs6_0311 | false=>bs6_0312)⟩,(fun | true=>bs6_0285 | false=>bs6_0286)⟩
theorem sbb8_0633 : Supported 6 bb8_0633 := ⟨True.intro,(fun | true=>bs6_0269 | false=>bs6_0270)⟩
theorem sbb8_0636 : Supported 6 bb8_0636 := ⟨True.intro,(fun | true=>bs6_0271 | false=>bs6_0272)⟩
theorem sbb8_0640 : Supported 6 bb8_0640 := ⟨(fun | true=>bs6_0158 | false=>bs6_0159),(fun | true=>bs6_0363 | false=>bs6_0364)⟩
theorem sbb8_0643 : Supported 6 bb8_0643 := ⟨(fun | true=>bs6_0160 | false=>bs6_0161),(fun | true=>bs6_0365 | false=>bs6_0366)⟩
theorem sbb8_0646 : Supported 6 bb8_0646 := ⟨(fun | true=>bs6_0212 | false=>bs6_0213),(fun | true=>bs6_0124 | false=>bs6_0125)⟩
theorem sbb8_0651 : Supported 6 bb8_0651 := ⟨⟨(fun | true=>bs6_0271 | false=>bs6_0272),(fun | true=>bs6_0291 | false=>bs6_0292)⟩,(fun | true=>bs6_0186 | false=>bs6_0187)⟩
theorem sbb8_0656 : Supported 6 bb8_0656 := (fun | true=>bs6_0186 | false=>bs6_0187)
theorem sbb8_0657 : Supported 6 bb8_0657 := (fun | true=>bs6_0285 | false=>bs6_0286)
theorem sbb8_0661 : Supported 6 bb8_0661 := (fun | true=>bs6_0036 | false=>bs6_0037)
theorem sbb8_0662 : Supported 6 bb8_0662 := ⟨True.intro,⟨True.intro,(fun | true=>bs6_0120 | false=>bs6_0121)⟩⟩
theorem sbb8_0668 : Supported 6 bb8_0668 := True.intro
theorem sbb8_0669 : Supported 6 bb8_0669 := ⟨True.intro,⟨True.intro,(fun | true=>bs6_0014 | false=>bs6_0015)⟩⟩
theorem sbb8_0676 : Supported 6 bb8_0676 := ⟨(fun | true=>bs6_0168 | false=>bs6_0169),⟨True.intro,(fun | true=>bs6_0032 | false=>bs6_0033)⟩⟩
theorem sbb8_0681 : Supported 6 bb8_0681 := (fun | true=>bs6_0088 | false=>bs6_0089)
theorem sbb8_0682 : Supported 6 bb8_0682 := ⟨(fun | true=>bs6_0088 | false=>bs6_0089),⟨True.intro,(fun | true=>bs6_0120 | false=>bs6_0121)⟩⟩
theorem sbb8_0693 : Supported 6 bb8_0693 := (fun | true=>bs6_0192 | false=>bs6_0193)
theorem sbb8_0694 : Supported 6 bb8_0694 := ⟨(fun | true=>bs6_0104 | false=>bs6_0105),⟨(fun | true=>bs6_0168 | false=>bs6_0169),(fun | true=>bs6_0190 | false=>bs6_0191)⟩⟩
theorem sbb8_0700 : Supported 6 bb8_0700 := (fun | true=>bs6_0202 | false=>bs6_0203)
theorem sbb8_0702 : Supported 6 bb8_0702 := (fun | true=>bs6_0114 | false=>bs6_0115)
theorem sbb8_0705 : Supported 6 bb8_0705 := (fun | true=>bs6_0120 | false=>bs6_0121)
theorem sbb8_0706 : Supported 6 bb8_0706 := ⟨⟨(fun | true=>bs6_0204 | false=>bs6_0205),(fun | true=>bs7_0106 | false=>bs7_0107)⟩,(fun | true=>bs6_0206 | false=>bs6_0207)⟩
theorem sbb8_0712 : Supported 6 bb8_0712 := ⟨⟨(fun | true=>bs6_0200 | false=>bs6_0201),(fun | true=>bs6_0297 | false=>bs6_0298)⟩,(fun | true=>bs6_0385 | false=>bs6_0386)⟩
theorem sbb8_0717 : Supported 6 bb8_0717 := (fun | true=>bs6_0385 | false=>bs6_0386)
theorem sbb8_0720 : Supported 6 bb8_0720 := ⟨(fun | true=>bs6_0168 | false=>bs6_0169),(fun | true=>bs6_0120 | false=>bs6_0121)⟩
theorem sbb8_0723 : Supported 6 bb8_0723 := ⟨(fun | true=>bs6_0182 | false=>bs6_0183),(fun | true=>bs6_0198 | false=>bs6_0199)⟩

end
end KiwiLean.S0047.BaseCert
