import KiwiLean.S0047.BaseGeo9Part025
import KiwiLean.S0047.BaseSigned7_001
import KiwiLean.S0047.BaseSigned7_002
import KiwiLean.S0047.BaseSigned7_004
import KiwiLean.S0047.BaseSigned7_005
import KiwiLean.S0047.BaseSigned7_006
import KiwiLean.S0047.BaseSigned7_007
import KiwiLean.S0047.BaseSigned7_008
import KiwiLean.S0047.BaseSigned7_011
import KiwiLean.S0047.BaseSigned7_012
import KiwiLean.S0047.BaseSigned7_016
import KiwiLean.S0047.BaseSigned7_022
import KiwiLean.S0047.BaseSigned7_023
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_3526 : Supported 7 bb9_3526 := ⟨(fun | true=>bs7_0586 | false=>bs7_0587),(fun | true=>bs7_0292 | false=>bs7_0293)⟩
theorem sbb9_3529 : Supported 7 bb9_3529 := ⟨(fun | true=>bs7_0586 | false=>bs7_0587),⟨(fun | true=>bs7_0840 | false=>bs7_0841),(fun | true=>bs7_0286 | false=>bs7_0287)⟩⟩
theorem sbb9_3536 : Supported 7 bb9_3536 := (fun | true=>bs7_0252 | false=>bs7_0253)
theorem sbb9_3538 : Supported 7 bb9_3538 := True.intro
theorem sbb9_3540 : Supported 7 bb9_3540 := (fun | true=>bs7_0252 | false=>bs7_0253)
theorem sbb9_3542 : Supported 7 bb9_3542 := (fun | true=>bs7_0456 | false=>bs7_0457)
theorem sbb9_3544 : Supported 7 bb9_3544 := ⟨(fun | true=>bs7_0274 | false=>bs7_0275),⟨True.intro,(fun | true=>bs7_0284 | false=>bs7_0285)⟩⟩
theorem sbb9_3549 : Supported 7 bb9_3549 := (fun | true=>bs7_0194 | false=>bs7_0195)
theorem sbb9_3553 : Supported 7 bb9_3553 := True.intro
theorem sbb9_3555 : Supported 7 bb9_3555 := ⟨(fun | true=>bs7_0794 | false=>bs7_0795),(fun | true=>bs7_0446 | false=>bs7_0447)⟩
theorem sbb9_3559 : Supported 7 bb9_3559 := ⟨⟨(fun | true=>bs7_0436 | false=>bs7_0437),(fun | true=>bs7_0576 | false=>bs7_0577)⟩,(fun | true=>bs7_0408 | false=>bs7_0409)⟩
theorem sbb9_3564 : Supported 7 bb9_3564 := (fun | true=>bs7_0408 | false=>bs7_0409)
theorem sbb9_3566 : Supported 7 bb9_3566 := True.intro
theorem sbb9_3568 : Supported 7 bb9_3568 := ⟨True.intro,⟨(fun | true=>bs7_0168 | false=>bs7_0169),(fun | true=>bs7_0158 | false=>bs7_0159)⟩⟩
theorem sbb9_3573 : Supported 7 bb9_3573 := ⟨True.intro,(fun | true=>bs7_0158 | false=>bs7_0159)⟩
theorem sbb9_3579 : Supported 7 bb9_3579 := True.intro
theorem sbb9_3580 : Supported 7 bb9_3580 := ⟨⟨True.intro,(fun | true=>bs7_0144 | false=>bs7_0145)⟩,(fun | true=>bs7_0144 | false=>bs7_0145)⟩
theorem sbb9_3586 : Supported 7 bb9_3586 := True.intro
theorem sbb9_3588 : Supported 7 bb9_3588 := True.intro
theorem sbb9_3590 : Supported 7 bb9_3590 := True.intro
theorem sbb9_3591 : Supported 7 bb9_3591 := ⟨⟨True.intro,(fun | true=>bs7_0070 | false=>bs7_0071)⟩,(fun | true=>bs7_0070 | false=>bs7_0071)⟩
theorem sbb9_3597 : Supported 7 bb9_3597 := True.intro
theorem sbb9_3599 : Supported 7 bb9_3599 := True.intro
theorem sbb9_3601 : Supported 7 bb9_3601 := True.intro
theorem sbb9_3603 : Supported 7 bb9_3603 := (fun | true=>bs7_0078 | false=>bs7_0079)
theorem sbb9_3606 : Supported 7 bb9_3606 := True.intro
theorem sbb9_3607 : Supported 7 bb9_3607 := ⟨⟨(fun | true=>bs7_0080 | false=>bs7_0081),(fun | true=>bs7_0156 | false=>bs7_0157)⟩,(fun | true=>bs7_0246 | false=>bs7_0247)⟩
theorem sbb9_3612 : Supported 7 bb9_3612 := ⟨True.intro,(fun | true=>bs7_0246 | false=>bs7_0247)⟩
theorem sbb9_3621 : Supported 7 bb9_3621 := (fun | true=>bs7_0166 | false=>bs7_0167)
theorem sbb9_3623 : Supported 7 bb9_3623 := True.intro
theorem sbb9_3626 : Supported 7 bb9_3626 := ⟨⟨(fun | true=>bs7_0150 | false=>bs7_0151),(fun | true=>bs7_0092 | false=>bs7_0093)⟩,(fun | true=>bs7_0092 | false=>bs7_0093)⟩
theorem sbb9_3631 : Supported 7 bb9_3631 := (fun | true=>bs7_0164 | false=>bs7_0165)
theorem sbb9_3632 : Supported 7 bb9_3632 := (fun | true=>bs7_0092 | false=>bs7_0093)
theorem sbb9_3633 : Supported 7 bb9_3633 := (fun | true=>bs7_0092 | false=>bs7_0093)
theorem sbb9_3635 : Supported 7 bb9_3635 := ⟨True.intro,True.intro⟩
theorem sbb9_3639 : Supported 7 bb9_3639 := ⟨⟨True.intro,(fun | true=>bs7_0098 | false=>bs7_0099)⟩,(fun | true=>bs7_0098 | false=>bs7_0099)⟩

end
end KiwiLean.S0047.BaseCert
