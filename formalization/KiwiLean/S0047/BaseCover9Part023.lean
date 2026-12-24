import KiwiLean.S0047.BaseGeo9Part023
import KiwiLean.S0047.BaseSigned7_005
import KiwiLean.S0047.BaseSigned7_007
import KiwiLean.S0047.BaseSigned7_008
import KiwiLean.S0047.BaseSigned7_009
import KiwiLean.S0047.BaseSigned7_010
import KiwiLean.S0047.BaseSigned7_011
import KiwiLean.S0047.BaseSigned7_012
import KiwiLean.S0047.BaseSigned7_013
import KiwiLean.S0047.BaseSigned7_014
import KiwiLean.S0047.BaseSigned7_016
import KiwiLean.S0047.BaseSigned7_017
import KiwiLean.S0047.BaseSigned7_018
import KiwiLean.S0047.BaseSigned7_022
import KiwiLean.S0047.BaseSigned7_023
import KiwiLean.S0047.BaseSigned7_024
import KiwiLean.S0047.BaseSigned7_028
import KiwiLean.S0047.BaseSigned7_029
import KiwiLean.S0047.BaseSigned7_034
import KiwiLean.S0047.BaseSigned7_040
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_3241 : Supported 7 bb9_3241 := ⟨(fun | true=>bs7_1230 | false=>bs7_1231),(fun | true=>bs7_0842 | false=>bs7_0843)⟩
theorem sbb9_3247 : Supported 7 bb9_3247 := (fun | true=>bs7_0422 | false=>bs7_0423)
theorem sbb9_3251 : Supported 7 bb9_3251 := ⟨(fun | true=>bs7_0442 | false=>bs7_0443),⟨True.intro,(fun | true=>bs7_0804 | false=>bs7_0805)⟩⟩
theorem sbb9_3257 : Supported 7 bb9_3257 := ⟨(fun | true=>bs7_0592 | false=>bs7_0593),(fun | true=>bs7_0804 | false=>bs7_0805)⟩
theorem sbb9_3260 : Supported 7 bb9_3260 := ⟨(fun | true=>bs7_1226 | false=>bs7_1227),(fun | true=>bs7_0592 | false=>bs7_0593)⟩
theorem sbb9_3264 : Supported 7 bb9_3264 := ⟨⟨(fun | true=>bs7_0592 | false=>bs7_0593),(fun | true=>bs7_0804 | false=>bs7_0805)⟩,(fun | true=>bs7_1038 | false=>bs7_1039)⟩
theorem sbb9_3269 : Supported 7 bb9_3269 := (fun | true=>bs7_0804 | false=>bs7_0805)
theorem sbb9_3271 : Supported 7 bb9_3271 := (fun | true=>bs7_0508 | false=>bs7_0509)
theorem sbb9_3273 : Supported 7 bb9_3273 := ⟨True.intro,⟨True.intro,(fun | true=>bs7_0506 | false=>bs7_0507)⟩⟩
theorem sbb9_3278 : Supported 7 bb9_3278 := ⟨⟨(fun | true=>bs7_0592 | false=>bs7_0593),(fun | true=>bs7_1038 | false=>bs7_1039)⟩,(fun | true=>bs7_1038 | false=>bs7_1039)⟩
theorem sbb9_3287 : Supported 7 bb9_3287 := ⟨(fun | true=>bs7_0308 | false=>bs7_0309),⟨(fun | true=>bs7_0352 | false=>bs7_0353),(fun | true=>bs7_0362 | false=>bs7_0363)⟩⟩
theorem sbb9_3293 : Supported 7 bb9_3293 := ⟨(fun | true=>bs7_0622 | false=>bs7_0623),(fun | true=>bs7_0662 | false=>bs7_0663)⟩
theorem sbb9_3296 : Supported 7 bb9_3296 := ⟨(fun | true=>bs7_0876 | false=>bs7_0877),(fun | true=>bs7_0622 | false=>bs7_0623)⟩
theorem sbb9_3301 : Supported 7 bb9_3301 := ⟨(fun | true=>bs7_0622 | false=>bs7_0623),(fun | true=>bs7_0868 | false=>bs7_0869)⟩
theorem sbb9_3304 : Supported 7 bb9_3304 := ⟨⟨(fun | true=>bs7_1252 | false=>bs7_1253),(fun | true=>bs7_1454 | false=>bs7_1455)⟩,(fun | true=>bs7_1076 | false=>bs7_1077)⟩
theorem sbb9_3309 : Supported 7 bb9_3309 := (fun | true=>bs7_1076 | false=>bs7_1077)
theorem sbb9_3313 : Supported 7 bb9_3313 := ⟨(fun | true=>bs7_0360 | false=>bs7_0361),True.intro⟩
theorem sbb9_3317 : Supported 7 bb9_3317 := True.intro
theorem sbb9_3318 : Supported 7 bb9_3318 := ⟨⟨(fun | true=>bs7_0350 | false=>bs7_0351),True.intro⟩,True.intro⟩
theorem sbb9_3324 : Supported 7 bb9_3324 := ⟨⟨(fun | true=>bs7_0642 | false=>bs7_0643),(fun | true=>bs7_0830 | false=>bs7_0831)⟩,(fun | true=>bs7_1062 | false=>bs7_1063)⟩
theorem sbb9_3329 : Supported 7 bb9_3329 := (fun | true=>bs7_0304 | false=>bs7_0305)
theorem sbb9_3331 : Supported 7 bb9_3331 := ⟨True.intro,(fun | true=>bs7_0296 | false=>bs7_0297)⟩
theorem sbb9_3334 : Supported 7 bb9_3334 := ⟨(fun | true=>bs7_0344 | false=>bs7_0345),True.intro⟩
theorem sbb9_3339 : Supported 7 bb9_3339 := (fun | true=>bs7_0204 | false=>bs7_0205)
theorem sbb9_3340 : Supported 7 bb9_3340 := ⟨(fun | true=>bs7_0464 | false=>bs7_0465),⟨(fun | true=>bs7_0522 | false=>bs7_0523),(fun | true=>bs7_0496 | false=>bs7_0497)⟩⟩
theorem sbb9_3345 : Supported 7 bb9_3345 := ⟨(fun | true=>bs7_0302 | false=>bs7_0303),⟨(fun | true=>bs7_0616 | false=>bs7_0617),(fun | true=>bs7_0496 | false=>bs7_0497)⟩⟩
theorem sbb9_3354 : Supported 7 bb9_3354 := ⟨(fun | true=>bs7_0282 | false=>bs7_0283),True.intro⟩
theorem sbb9_3359 : Supported 7 bb9_3359 := (fun | true=>bs7_0466 | false=>bs7_0467)
theorem sbb9_3360 : Supported 7 bb9_3360 := ⟨True.intro,⟨(fun | true=>bs7_0306 | false=>bs7_0307),True.intro⟩⟩
theorem sbb9_3365 : Supported 7 bb9_3365 := True.intro
theorem sbb9_3368 : Supported 7 bb9_3368 := ⟨(fun | true=>bs7_0332 | false=>bs7_0333),(fun | true=>bs7_0618 | false=>bs7_0619)⟩
theorem sbb9_3371 : Supported 7 bb9_3371 := ⟨True.intro,True.intro⟩
theorem sbb9_3374 : Supported 7 bb9_3374 := True.intro
theorem sbb9_3378 : Supported 7 bb9_3378 := ⟨(fun | true=>bs7_0332 | false=>bs7_0333),⟨(fun | true=>bs7_0346 | false=>bs7_0347),(fun | true=>bs7_0358 | false=>bs7_0359)⟩⟩
theorem sbb9_3383 : Supported 7 bb9_3383 := ⟨(fun | true=>bs7_0346 | false=>bs7_0347),(fun | true=>bs7_0482 | false=>bs7_0483)⟩
theorem sbb9_3386 : Supported 7 bb9_3386 := ⟨⟨(fun | true=>bs7_0340 | false=>bs7_0341),(fun | true=>bs7_0324 | false=>bs7_0325)⟩,True.intro⟩

end
end KiwiLean.S0047.BaseCert
