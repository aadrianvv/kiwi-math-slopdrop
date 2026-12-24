import KiwiLean.S0047.BaseGeo8Part003
import KiwiLean.S0047.BaseSigned6_000
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_003
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_005
import KiwiLean.S0047.BaseSigned6_006
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_008
import KiwiLean.S0047.BaseSigned6_009
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb8_0426 : Supported 6 bb8_0426 := (fun | true=>bs6_0034 | false=>bs6_0035)
theorem sbb8_0427 : Supported 6 bb8_0427 := ⟨(fun | true=>bs6_0102 | false=>bs6_0103),⟨True.intro,(fun | true=>bs6_0050 | false=>bs6_0051)⟩⟩
theorem sbb8_0434 : Supported 6 bb8_0434 := (fun | true=>bs6_0122 | false=>bs6_0123)
theorem sbb8_0436 : Supported 6 bb8_0436 := ⟨⟨True.intro,(fun | true=>bs6_0297 | false=>bs6_0298)⟩,True.intro⟩
theorem sbb8_0441 : Supported 6 bb8_0441 := ⟨True.intro,(fun | true=>bs6_0204 | false=>bs6_0205)⟩
theorem sbb8_0444 : Supported 6 bb8_0444 := ⟨(fun | true=>bs6_0070 | false=>bs6_0071),⟨True.intro,(fun | true=>bs6_0066 | false=>bs6_0067)⟩⟩
theorem sbb8_0451 : Supported 6 bb8_0451 := ⟨⟨True.intro,True.intro⟩,(fun | true=>bs6_0126 | false=>bs6_0127)⟩
theorem sbb8_0456 : Supported 6 bb8_0456 := (fun | true=>bs6_0064 | false=>bs6_0065)
theorem sbb8_0458 : Supported 6 bb8_0458 := ⟨(fun | true=>bs6_0164 | false=>bs6_0165),⟨True.intro,(fun | true=>bs6_0120 | false=>bs6_0121)⟩⟩
theorem sbb8_0463 : Supported 6 bb8_0463 := ⟨(fun | true=>bs6_0060 | false=>bs6_0061),⟨True.intro,(fun | true=>bs6_0034 | false=>bs6_0035)⟩⟩
theorem sbb8_0470 : Supported 6 bb8_0470 := (fun | true=>bs6_0212 | false=>bs6_0213)
theorem sbb8_0472 : Supported 6 bb8_0472 := ⟨True.intro,(fun | true=>bs6_0192 | false=>bs6_0193)⟩
theorem sbb8_0475 : Supported 6 bb8_0475 := ⟨True.intro,⟨(fun | true=>bs6_0088 | false=>bs6_0089),(fun | true=>bs6_0180 | false=>bs6_0181)⟩⟩
theorem sbb8_0481 : Supported 6 bb8_0481 := ⟨(fun | true=>bs6_0194 | false=>bs6_0195),(fun | true=>bs6_0136 | false=>bs6_0137)⟩
theorem sbb8_0485 : Supported 6 bb8_0485 := ⟨True.intro,⟨(fun | true=>bs6_0190 | false=>bs6_0191),(fun | true=>bs6_0204 | false=>bs6_0205)⟩⟩
theorem sbb8_0491 : Supported 6 bb8_0491 := ⟨⟨True.intro,(fun | true=>bs6_0204 | false=>bs6_0205)⟩,(fun | true=>bs6_0138 | false=>bs6_0139)⟩
theorem sbb8_0496 : Supported 6 bb8_0496 := (fun | true=>bs6_0220 | false=>bs6_0221)
theorem sbb8_0497 : Supported 6 bb8_0497 := ⟨True.intro,⟨True.intro,True.intro⟩⟩
theorem sbb8_0506 : Supported 6 bb8_0506 := ⟨(fun | true=>bs6_0240 | false=>bs6_0241),⟨(fun | true=>bs6_0244 | false=>bs6_0245),(fun | true=>bs6_0226 | false=>bs6_0227)⟩⟩
theorem sbb8_0511 : Supported 6 bb8_0511 := ⟨(fun | true=>bs6_0335 | false=>bs6_0336),(fun | true=>bs6_0315 | false=>bs6_0316)⟩
theorem sbb8_0514 : Supported 6 bb8_0514 := (fun | true=>bs6_0315 | false=>bs6_0316)
theorem sbb8_0516 : Supported 6 bb8_0516 := (fun | true=>bs6_0168 | false=>bs6_0169)
theorem sbb8_0519 : Supported 6 bb8_0519 := ⟨(fun | true=>bs6_0202 | false=>bs6_0203),(fun | true=>bs6_0218 | false=>bs6_0219)⟩
theorem sbb8_0522 : Supported 6 bb8_0522 := ⟨⟨True.intro,True.intro⟩,True.intro⟩
theorem sbb8_0528 : Supported 6 bb8_0528 := ⟨⟨True.intro,(fun | true=>bs6_0204 | false=>bs6_0205)⟩,(fun | true=>bs6_0120 | false=>bs6_0121)⟩
theorem sbb8_0533 : Supported 6 bb8_0533 := ⟨⟨(fun | true=>bs6_0120 | false=>bs6_0121),(fun | true=>bs6_0313 | false=>bs6_0314)⟩,(fun | true=>bs6_0313 | false=>bs6_0314)⟩
theorem sbb8_0540 : Supported 6 bb8_0540 := (fun | true=>bs6_0236 | false=>bs6_0237)
theorem sbb8_0543 : Supported 6 bb8_0543 := ⟨True.intro,(fun | true=>bs6_0164 | false=>bs6_0165)⟩
theorem sbb8_0546 : Supported 6 bb8_0546 := ⟨True.intro,(fun | true=>bs6_0112 | false=>bs6_0113)⟩
theorem sbb8_0549 : Supported 6 bb8_0549 := ⟨True.intro,(fun | true=>bs6_0178 | false=>bs6_0179)⟩
theorem sbb8_0555 : Supported 6 bb8_0555 := True.intro
theorem sbb8_0556 : Supported 6 bb8_0556 := ⟨True.intro,⟨(fun | true=>bs6_0076 | false=>bs6_0077),(fun | true=>bs6_0265 | false=>bs6_0266)⟩⟩
theorem sbb8_0561 : Supported 6 bb8_0561 := ⟨True.intro,⟨True.intro,(fun | true=>bs6_0082 | false=>bs6_0083)⟩⟩
theorem sbb8_0567 : Supported 6 bb8_0567 := ⟨⟨True.intro,(fun | true=>bs6_0265 | false=>bs6_0266)⟩,(fun | true=>bs6_0026 | false=>bs6_0027)⟩
theorem sbb8_0572 : Supported 6 bb8_0572 := ⟨True.intro,(fun | true=>bs6_0172 | false=>bs6_0173)⟩
theorem sbb8_0578 : Supported 6 bb8_0578 := ⟨⟨(fun | true=>bs6_0379 | false=>bs6_0380),(fun | true=>bs6_0224 | false=>bs6_0225)⟩,(fun | true=>bs6_0309 | false=>bs6_0310)⟩

end
end KiwiLean.S0047.BaseCert
