import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned6_016
import KiwiLean.S0047.BaseSigned6_017
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_1152 : CodeSupport 7 [9,7,5,4,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1153 : CodeSupport 7 [9,7,5,4,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0607 (by decide +kernel)
theorem bs7_1154 : CodeSupport 7 [9,7,6,3,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1155 : CodeSupport 7 [9,7,6,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0615 (by decide +kernel)
theorem bs7_1156 : CodeSupport 7 [9,7,6,4,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1157 : CodeSupport 7 [9,7,6,4,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0616 (by decide +kernel)
theorem bs7_1158 : CodeSupport 7 [9,7,7,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1159 : CodeSupport 7 [9,7,7,3,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0617 (by decide +kernel)
theorem bs7_1160 : CodeSupport 7 [9,8,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0554 (by decide +kernel)
theorem bs7_1161 : CodeSupport 7 [9,8,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0555 (by decide +kernel)
theorem bs7_1162 : CodeSupport 7 [9,8,3,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0582 (by decide +kernel)
theorem bs7_1163 : CodeSupport 7 [9,8,3,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0583 (by decide +kernel)
theorem bs7_1164 : CodeSupport 7 [9,8,5,2,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1165 : CodeSupport 7 [9,8,5,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0613 (by decide +kernel)
theorem bs7_1166 : CodeSupport 7 [9,8,7,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1167 : CodeSupport 7 [9,8,7,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0621 (by decide +kernel)
theorem bs7_1168 : CodeSupport 7 [9,8,7,4] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1169 : CodeSupport 7 [9,8,7,4] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0623 (by decide +kernel)
theorem bs7_1170 : CodeSupport 7 [9,8,8,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1171 : CodeSupport 7 [9,8,8,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0621 (by decide +kernel)
theorem bs7_1172 : CodeSupport 7 [9,9,3,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0601 (by decide +kernel)
theorem bs7_1173 : CodeSupport 7 [9,9,3,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0602 (by decide +kernel)
theorem bs7_1174 : CodeSupport 7 [9,9,4,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0609 (by decide +kernel)
theorem bs7_1175 : CodeSupport 7 [9,9,4,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0610 (by decide +kernel)
theorem bs7_1176 : CodeSupport 7 [9,9,7,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1177 : CodeSupport 7 [9,9,7,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0625 (by decide +kernel)
theorem bs7_1178 : CodeSupport 7 [9,9,8,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_1179 : CodeSupport 7 [9,9,8,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0626 (by decide +kernel)
theorem bs7_1180 : CodeSupport 7 [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0074 (by decide +kernel)
theorem bs7_1181 : CodeSupport 7 [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0075 (by decide +kernel)
theorem bs7_1182 : CodeSupport 7 [10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0152 (by decide +kernel)
theorem bs7_1183 : CodeSupport 7 [10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0153 (by decide +kernel)
theorem bs7_1184 : CodeSupport 7 [10,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0154 (by decide +kernel)
theorem bs7_1185 : CodeSupport 7 [10,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0155 (by decide +kernel)
theorem bs7_1186 : CodeSupport 7 [10,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0156 (by decide +kernel)
theorem bs7_1187 : CodeSupport 7 [10,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0157 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
