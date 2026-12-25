import KiwiLean.S0047.BaseGeo9Part032
import KiwiLean.S0047.BaseSigned7_011
import KiwiLean.S0047.BaseSigned7_017
import KiwiLean.S0047.BaseSigned7_018
import KiwiLean.S0047.BaseSigned7_019
import KiwiLean.S0047.BaseSigned7_020
import KiwiLean.S0047.BaseSigned7_021
import KiwiLean.S0047.BaseSigned7_023
import KiwiLean.S0047.BaseSigned7_024
import KiwiLean.S0047.BaseSigned7_025
import KiwiLean.S0047.BaseSigned7_026
import KiwiLean.S0047.BaseSigned7_027
import KiwiLean.S0047.BaseSigned7_029
import KiwiLean.S0047.BaseSigned7_030
import KiwiLean.S0047.BaseSigned7_031
import KiwiLean.S0047.BaseSigned7_032
import KiwiLean.S0047.BaseSigned7_035
import KiwiLean.S0047.BaseSigned7_036
import KiwiLean.S0047.BaseSigned7_037
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_4517 : Supported 7 bb9_4517 := (fun | true=>bs7_0632 | false=>bs7_0633)
theorem sbb9_4520 : Supported 7 bb9_4520 := ⟨(fun | true=>bs7_0944 | false=>bs7_0945),⟨(fun | true=>bs7_0942 | false=>bs7_0943),(fun | true=>bs7_0714 | false=>bs7_0715)⟩⟩
theorem sbb9_4527 : Supported 7 bb9_4527 := ⟨(fun | true=>bs7_0728 | false=>bs7_0729),(fun | true=>bs7_0632 | false=>bs7_0633)⟩
theorem sbb9_4530 : Supported 7 bb9_4530 := ⟨⟨(fun | true=>bs7_1134 | false=>bs7_1135),(fun | true=>bs7_1324 | false=>bs7_1325)⟩,(fun | true=>bs7_1130 | false=>bs7_1131)⟩
theorem sbb9_4535 : Supported 7 bb9_4535 := ⟨⟨(fun | true=>bs7_0982 | false=>bs7_0983),(fun | true=>bs7_0914 | false=>bs7_0915)⟩,(fun | true=>bs7_0960 | false=>bs7_0961)⟩
theorem sbb9_4541 : Supported 7 bb9_4541 := ⟨(fun | true=>bs7_0750 | false=>bs7_0751),(fun | true=>bs7_0712 | false=>bs7_0713)⟩
theorem sbb9_4544 : Supported 7 bb9_4544 := ⟨⟨(fun | true=>bs7_1156 | false=>bs7_1157),(fun | true=>bs7_1136 | false=>bs7_1137)⟩,(fun | true=>bs7_1144 | false=>bs7_1145)⟩
theorem sbb9_4557 : Supported 7 bb9_4557 := ⟨(fun | true=>bs7_0644 | false=>bs7_0645),(fun | true=>bs7_0692 | false=>bs7_0693)⟩
theorem sbb9_4560 : Supported 7 bb9_4560 := ⟨(fun | true=>bs7_0684 | false=>bs7_0685),(fun | true=>bs7_0734 | false=>bs7_0735)⟩
theorem sbb9_4564 : Supported 7 bb9_4564 := ⟨(fun | true=>bs7_0724 | false=>bs7_0725),(fun | true=>bs7_0744 | false=>bs7_0745)⟩
theorem sbb9_4567 : Supported 7 bb9_4567 := ⟨(fun | true=>bs7_0748 | false=>bs7_0749),(fun | true=>bs7_0752 | false=>bs7_0753)⟩
theorem sbb9_4572 : Supported 7 bb9_4572 := ⟨(fun | true=>bs7_0860 | false=>bs7_0861),(fun | true=>bs7_0896 | false=>bs7_0897)⟩
theorem sbb9_4575 : Supported 7 bb9_4575 := ⟨(fun | true=>bs7_0894 | false=>bs7_0895),(fun | true=>bs7_0932 | false=>bs7_0933)⟩
theorem sbb9_4578 : Supported 7 bb9_4578 := ⟨⟨(fun | true=>bs7_0922 | false=>bs7_0923),(fun | true=>bs7_0938 | false=>bs7_0939)⟩,(fun | true=>bs7_0942 | false=>bs7_0943)⟩
theorem sbb9_4584 : Supported 7 bb9_4584 := ⟨(fun | true=>bs7_1152 | false=>bs7_1153),(fun | true=>bs7_1092 | false=>bs7_1093)⟩
theorem sbb9_4587 : Supported 7 bb9_4587 := ⟨(fun | true=>bs7_1334 | false=>bs7_1335),(fun | true=>bs7_1288 | false=>bs7_1289)⟩
theorem sbb9_4591 : Supported 7 bb9_4591 := (fun | true=>bs7_0978 | false=>bs7_0979)
theorem sbb9_4593 : Supported 7 bb9_4593 := ⟨⟨(fun | true=>bs7_0918 | false=>bs7_0919),(fun | true=>bs7_1322 | false=>bs7_1323)⟩,(fun | true=>bs7_0966 | false=>bs7_0967)⟩
theorem sbb9_4598 : Supported 7 bb9_4598 := (fun | true=>bs7_0922 | false=>bs7_0923)
theorem sbb9_4601 : Supported 7 bb9_4601 := (fun | true=>bs7_0950 | false=>bs7_0951)
theorem sbb9_4603 : Supported 7 bb9_4603 := ⟨(fun | true=>bs7_0946 | false=>bs7_0947),(fun | true=>bs7_0724 | false=>bs7_0725)⟩
theorem sbb9_4607 : Supported 7 bb9_4607 := ⟨⟨(fun | true=>bs7_0734 | false=>bs7_0735),(fun | true=>bs7_0976 | false=>bs7_0977)⟩,(fun | true=>bs7_0744 | false=>bs7_0745)⟩
theorem sbb9_4612 : Supported 7 bb9_4612 := (fun | true=>bs7_1148 | false=>bs7_1149)
theorem sbb9_4613 : Supported 7 bb9_4613 := ⟨⟨(fun | true=>bs7_0758 | false=>bs7_0759),(fun | true=>bs7_0744 | false=>bs7_0745)⟩,(fun | true=>bs7_0980 | false=>bs7_0981)⟩
theorem sbb9_4621 : Supported 7 bb9_4621 := ⟨(fun | true=>bs7_0728 | false=>bs7_0729),(fun | true=>bs7_0412 | false=>bs7_0413)⟩
theorem sbb9_4627 : Supported 7 bb9_4627 := ⟨(fun | true=>bs7_0726 | false=>bs7_0727),(fun | true=>bs7_0746 | false=>bs7_0747)⟩
theorem sbb9_4630 : Supported 7 bb9_4630 := ⟨(fun | true=>bs7_0924 | false=>bs7_0925),(fun | true=>bs7_0940 | false=>bs7_0941)⟩
theorem sbb9_4633 : Supported 7 bb9_4633 := (fun | true=>bs7_0968 | false=>bs7_0969)
theorem sbb9_4634 : Supported 7 bb9_4634 := (fun | true=>bs7_0678 | false=>bs7_0679)
theorem sbb9_4638 : Supported 7 bb9_4638 := ⟨⟨(fun | true=>bs7_0726 | false=>bs7_0727),(fun | true=>bs7_0746 | false=>bs7_0747)⟩,(fun | true=>bs7_0746 | false=>bs7_0747)⟩
theorem sbb9_4643 : Supported 7 bb9_4643 := (fun | true=>bs7_0678 | false=>bs7_0679)
theorem sbb9_4644 : Supported 7 bb9_4644 := ⟨(fun | true=>bs7_0738 | false=>bs7_0739),(fun | true=>bs7_0654 | false=>bs7_0655)⟩
theorem sbb9_4647 : Supported 7 bb9_4647 := ⟨(fun | true=>bs7_0934 | false=>bs7_0935),(fun | true=>bs7_0862 | false=>bs7_0863)⟩
theorem sbb9_4654 : Supported 7 bb9_4654 := ⟨⟨(fun | true=>bs7_1116 | false=>bs7_1117),(fun | true=>bs7_1142 | false=>bs7_1143)⟩,(fun | true=>bs7_1142 | false=>bs7_1143)⟩
theorem sbb9_4659 : Supported 7 bb9_4659 := ⟨(fun | true=>bs7_1306 | false=>bs7_1307),(fun | true=>bs7_1328 | false=>bs7_1329)⟩
theorem sbb9_4662 : Supported 7 bb9_4662 := (fun | true=>bs7_1054 | false=>bs7_1055)

end
end KiwiLean.S0047.BaseCert
