import KiwiLean.S0047.BaseGeo8Part002
import KiwiLean.S0047.BaseSigned6_000
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_005
import KiwiLean.S0047.BaseSigned6_006
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_009
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.BaseSigned6_011
import KiwiLean.S0047.BaseSigned6_013
import KiwiLean.S0047.BaseSigned6_014
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_016
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.BaseSigned6_019
import KiwiLean.S0047.BaseSigned6_020
import KiwiLean.S0047.BaseSigned6_021
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb8_0285 : Supported 6 bb8_0285 := ⟨(fun | true=>bs6_0780 | false=>bs6_0781),(fun | true=>bs6_0761 | false=>bs6_0762)⟩
theorem sbb8_0291 : Supported 6 bb8_0291 := (fun | true=>bs6_0527 | false=>bs6_0528)
theorem sbb8_0292 : Supported 6 bb8_0292 := ⟨⟨(fun | true=>bs6_0618 | false=>bs6_0619),(fun | true=>bs6_0624 | false=>bs6_0625)⟩,(fun | true=>bs6_0611 | false=>bs6_0612)⟩
theorem sbb8_0297 : Supported 6 bb8_0297 := ⟨⟨(fun | true=>bs6_0743 | false=>bs6_0744),(fun | true=>bs6_0725 | false=>bs6_0726)⟩,(fun | true=>bs6_0733 | false=>bs6_0734)⟩
theorem sbb8_0303 : Supported 6 bb8_0303 := ⟨(fun | true=>bs6_0550 | false=>bs6_0551),(fun | true=>bs6_0538 | false=>bs6_0539)⟩
theorem sbb8_0307 : Supported 6 bb8_0307 := ⟨⟨(fun | true=>bs6_0546 | false=>bs6_0547),(fun | true=>bs6_0687 | false=>bs6_0688)⟩,(fun | true=>bs6_0548 | false=>bs6_0549)⟩
theorem sbb8_0312 : Supported 6 bb8_0312 := (fun | true=>bs6_0548 | false=>bs6_0549)
theorem sbb8_0315 : Supported 6 bb8_0315 := ⟨⟨(fun | true=>bs6_0206 | false=>bs6_0207),(fun | true=>bs6_0478 | false=>bs6_0479)⟩,(fun | true=>bs6_0222 | false=>bs6_0223)⟩
theorem sbb8_0320 : Supported 6 bb8_0320 := (fun | true=>bs6_0389 | false=>bs6_0390)
theorem sbb8_0322 : Supported 6 bb8_0322 := ⟨⟨(fun | true=>bs6_0343 | false=>bs6_0344),(fun | true=>bs6_0222 | false=>bs6_0223)⟩,(fun | true=>bs6_0478 | false=>bs6_0479)⟩
theorem sbb8_0333 : Supported 6 bb8_0333 := (fun | true=>bs6_0148 | false=>bs6_0149)
theorem sbb8_0334 : Supported 6 bb8_0334 := ⟨⟨True.intro,(fun | true=>bs6_0150 | false=>bs6_0151)⟩,(fun | true=>bs6_0148 | false=>bs6_0149)⟩
theorem sbb8_0339 : Supported 6 bb8_0339 := (fun | true=>bs6_0148 | false=>bs6_0149)
theorem sbb8_0340 : Supported 6 bb8_0340 := (fun | true=>bs6_0148 | false=>bs6_0149)
theorem sbb8_0343 : Supported 6 bb8_0343 := ⟨(fun | true=>bs6_0250 | false=>bs6_0251),⟨(fun | true=>bs6_0252 | false=>bs6_0253),(fun | true=>bs6_0262 | false=>bs6_0263)⟩⟩
theorem sbb8_0348 : Supported 6 bb8_0348 := (fun | true=>bs6_0260 | false=>bs6_0261)
theorem sbb8_0349 : Supported 6 bb8_0349 := ⟨(fun | true=>bs6_0349 | false=>bs6_0350),(fun | true=>bs6_0351 | false=>bs6_0352)⟩
theorem sbb8_0353 : Supported 6 bb8_0353 := (fun | true=>bs6_0424 | false=>bs6_0425)
theorem sbb8_0354 : Supported 6 bb8_0354 := ⟨(fun | true=>bs6_0426 | false=>bs6_0427),⟨(fun | true=>bs6_0148 | false=>bs6_0149),(fun | true=>bs6_0415 | false=>bs6_0416)⟩⟩
theorem sbb8_0363 : Supported 6 bb8_0363 := ⟨(fun | true=>bs6_0519 | false=>bs6_0520),(fun | true=>bs6_0771 | false=>bs6_0772)⟩
theorem sbb8_0366 : Supported 6 bb8_0366 := ⟨(fun | true=>bs6_0519 | false=>bs6_0520),(fun | true=>bs6_0723 | false=>bs6_0724)⟩
theorem sbb8_0369 : Supported 6 bb8_0369 := ⟨(fun | true=>bs6_0500 | false=>bs6_0501),(fun | true=>bs6_0517 | false=>bs6_0518)⟩
theorem sbb8_0372 : Supported 6 bb8_0372 := (fun | true=>bs6_0541 | false=>bs6_0542)
theorem sbb8_0373 : Supported 6 bb8_0373 := ⟨(fun | true=>bs6_0230 | false=>bs6_0231),(fun | true=>bs6_0341 | false=>bs6_0342)⟩
theorem sbb8_0382 : Supported 6 bb8_0382 := True.intro
theorem sbb8_0384 : Supported 6 bb8_0384 := ⟨True.intro,True.intro⟩
theorem sbb8_0388 : Supported 6 bb8_0388 := True.intro
theorem sbb8_0390 : Supported 6 bb8_0390 := True.intro
theorem sbb8_0392 : Supported 6 bb8_0392 := ⟨True.intro,⟨True.intro,(fun | true=>bs6_0144 | false=>bs6_0145)⟩⟩
theorem sbb8_0397 : Supported 6 bb8_0397 := ⟨True.intro,(fun | true=>bs6_0144 | false=>bs6_0145)⟩
theorem sbb8_0400 : Supported 6 bb8_0400 := True.intro
theorem sbb8_0403 : Supported 6 bb8_0403 := ⟨⟨True.intro,True.intro⟩,True.intro⟩
theorem sbb8_0408 : Supported 6 bb8_0408 := ⟨True.intro,True.intro⟩
theorem sbb8_0411 : Supported 6 bb8_0411 := True.intro
theorem sbb8_0419 : Supported 6 bb8_0419 := True.intro
theorem sbb8_0421 : Supported 6 bb8_0421 := ⟨⟨True.intro,(fun | true=>bs6_0036 | false=>bs6_0037)⟩,(fun | true=>bs6_0034 | false=>bs6_0035)⟩

end
end KiwiLean.S0047.BaseCert
