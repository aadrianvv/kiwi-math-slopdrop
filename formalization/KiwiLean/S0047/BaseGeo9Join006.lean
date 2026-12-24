import KiwiLean.S0047.BaseGeo9Join005
import KiwiLean.S0047.BaseGeo9Part007
import KiwiLean.S0047.BaseGeo9Part008
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1100 : Cover := .fork 0 15 bb9_1101 bb9_1108
theorem cbb9_1100 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 3 3) 19 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 17) bb9_1100=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1101,cbb9_1108⟩
def bb9_1098 : Cover := .fork 19 0 bb9_1099 bb9_1100
theorem cbb9_1098 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 17) bb9_1098=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1099,cbb9_1100⟩
def bb9_1086 : Cover := .fork 3 2 bb9_1087 bb9_1098
theorem cbb9_1086 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 17) bb9_1086=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1087,cbb9_1098⟩
def bb9_1113 : Cover := .fork 0 18 bb9_1114 bb9_1117
theorem cbb9_1113 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 2 2) 3 1) 0 21) 0 19) bb9_1113=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1114,cbb9_1117⟩
def bb9_1120 : Cover := .fork 0 20 bb9_1121 bb9_1124
theorem cbb9_1120 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) 0 20) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 2 2) 3 1) 0 21) bb9_1120=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1121,cbb9_1124⟩
def bb9_1112 : Cover := .fork 0 19 bb9_1113 bb9_1120
theorem cbb9_1112 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 2 2) 3 1) 0 21) bb9_1112=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1113,cbb9_1120⟩
def bb9_1128 : Cover := .fork 0 22 bb9_1129 bb9_1132
theorem cbb9_1128 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) 0 22) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 2 2) 3 1) 0 23) bb9_1128=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1129,cbb9_1132⟩
def bb9_1127 : Cover := .fork 0 23 bb9_1128 bb9_1135
theorem cbb9_1127 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) 0 22) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 2 2) 3 1) bb9_1127=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1128,cbb9_1135⟩
def bb9_1111 : Cover := .fork 0 21 bb9_1112 bb9_1127
theorem cbb9_1111 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 2 2) 3 1) bb9_1111=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1112,cbb9_1127⟩
def bb9_1138 : Cover := .fork 1 2 bb9_1139 bb9_1142
theorem cbb9_1138 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) 3 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 2 2) 0 20) 1 3) bb9_1138=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1139,cbb9_1142⟩
def bb9_1137 : Cover := .fork 1 3 bb9_1138 bb9_1145
theorem cbb9_1137 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) 3 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 2 2) 0 20) bb9_1137=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1138,cbb9_1145⟩
def bb9_1136 : Cover := .fork 0 20 bb9_1137 bb9_1150
theorem cbb9_1136 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) 3 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 2 2) bb9_1136=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1137,cbb9_1150⟩
def bb9_1110 : Cover := .fork 3 1 bb9_1111 bb9_1136
theorem cbb9_1110 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 2 2) bb9_1110=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1111,cbb9_1136⟩
def bb9_1153 : Cover := .fork 0 18 bb9_1154 bb9_1159
theorem cbb9_1153 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 4 1) 0 19) bb9_1153=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1154,cbb9_1159⟩
def bb9_1152 : Cover := .fork 0 19 bb9_1153 bb9_1162
theorem cbb9_1152 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 4 1) bb9_1152=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1153,cbb9_1162⟩
def bb9_1151 : Cover := .fork 4 1 bb9_1152 bb9_1163
theorem cbb9_1151 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) 2 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) bb9_1151=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1152,cbb9_1163⟩
def bb9_1109 : Cover := .fork 2 2 bb9_1110 bb9_1151
theorem cbb9_1109 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 0 18) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) bb9_1109=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1110,cbb9_1151⟩
def bb9_1085 : Cover := .fork 0 17 bb9_1086 bb9_1109
theorem cbb9_1085 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) bb9_1085=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1086,cbb9_1109⟩
def bb9_0921 : Cover := .fork 0 14 bb9_0922 bb9_1085
theorem cbb9_0921 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) bb9_0921=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0922,cbb9_1085⟩
def bb9_0705 : Cover := .fork 0 10 bb9_0706 bb9_0921
theorem cbb9_0705 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 17 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) bb9_0705=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0706,cbb9_0921⟩
def bb9_1172 : Cover := .fork 0 11 bb9_1173 bb9_1176
theorem cbb9_1172 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 12) 4 1) 28 0) bb9_1172=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1173,cbb9_1176⟩
def bb9_1170 : Cover := .fork 0 10 bb9_1171 bb9_1172
theorem cbb9_1170 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 12) 4 1) 28 0) bb9_1170=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1171,cbb9_1172⟩
def bb9_1182 : Cover := .fork 0 9 bb9_1183 bb9_1188
theorem cbb9_1182 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 28 1) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 12) 4 1) 2 2) bb9_1182=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1183,cbb9_1188⟩
def bb9_1181 : Cover := .fork 2 2 bb9_1182 bb9_1189
theorem cbb9_1181 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 28 1) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 12) 4 1) bb9_1181=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1182,cbb9_1189⟩
def bb9_1179 : Cover := .fork 0 7 bb9_1180 bb9_1181
theorem cbb9_1179 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 28 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 12) 4 1) bb9_1179=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1180,cbb9_1181⟩
def bb9_1169 : Cover := .fork 28 0 bb9_1170 bb9_1179
theorem cbb9_1169 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 12) 4 1) bb9_1169=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1170,cbb9_1179⟩
def bb9_1196 : Cover := .fork 2 5 bb9_1197 bb9_1202
theorem cbb9_1196 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 4 2) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 12) bb9_1196=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1197,cbb9_1202⟩
def bb9_1190 : Cover := .fork 2 4 bb9_1191 bb9_1196
theorem cbb9_1190 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 12) bb9_1190=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1191,cbb9_1196⟩
def bb9_1168 : Cover := .fork 4 1 bb9_1169 bb9_1190
theorem cbb9_1168 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 12) bb9_1168=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1169,cbb9_1190⟩
def bb9_1212 : Cover := .fork 2 4 bb9_1213 bb9_1218
theorem cbb9_1212 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 0 13) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 15) bb9_1212=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1213,cbb9_1218⟩
def bb9_1208 : Cover := .fork 4 1 bb9_1209 bb9_1212
theorem cbb9_1208 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 15) bb9_1208=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1209,cbb9_1212⟩
def bb9_1220 : Cover := .fork 0 16 bb9_1221 bb9_1224
theorem cbb9_1220 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 0 13) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 0 17) bb9_1220=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1221,cbb9_1224⟩
def bb9_1230 : Cover := .fork 0 19 bb9_1231 bb9_1236
theorem cbb9_1230 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 0 13) 0 16) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) 3 1) bb9_1230=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1231,cbb9_1236⟩
def bb9_1229 : Cover := .fork 3 1 bb9_1230 bb9_1237
theorem cbb9_1229 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 0 13) 0 16) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) bb9_1229=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1230,cbb9_1237⟩
def bb9_1219 : Cover := .fork 0 17 bb9_1220 bb9_1229
theorem cbb9_1219 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 0 13) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) bb9_1219=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1220,cbb9_1229⟩
def bb9_1207 : Cover := .fork 0 15 bb9_1208 bb9_1219
theorem cbb9_1207 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) bb9_1207=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1208,cbb9_1219⟩
def bb9_1167 : Cover := .fork 0 12 bb9_1168 bb9_1207
theorem cbb9_1167 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 5 1) bb9_1167=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1168,cbb9_1207⟩
def bb9_1241 : Cover := .fork 26 0 bb9_1242 bb9_1243
theorem cbb9_1241 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 6 1) 0 10) 2 4) bb9_1241=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1242,cbb9_1243⟩
def bb9_1249 : Cover := .fork 4 2 bb9_1250 bb9_1253
theorem cbb9_1249 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 6 1) 0 10) 2 5) bb9_1249=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1250,cbb9_1253⟩
def bb9_1256 : Cover := .fork 4 2 bb9_1257 bb9_1260
theorem cbb9_1256 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 2 5) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 6 1) 0 10) bb9_1256=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1257,cbb9_1260⟩
def bb9_1248 : Cover := .fork 2 5 bb9_1249 bb9_1256
theorem cbb9_1248 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 6 1) 0 10) bb9_1248=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1249,cbb9_1256⟩
def bb9_1240 : Cover := .fork 2 4 bb9_1241 bb9_1248
theorem cbb9_1240 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 6 1) 0 10) bb9_1240=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1241,cbb9_1248⟩
def bb9_1265 : Cover := .fork 2 3 bb9_1266 bb9_1269
theorem cbb9_1265 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 6 1) 0 13) 2 4) bb9_1265=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1266,cbb9_1269⟩
def bb9_1264 : Cover := .fork 2 4 bb9_1265 bb9_1272
theorem cbb9_1264 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 6 1) 0 13) bb9_1264=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1265,cbb9_1272⟩
def bb9_1277 : Cover := .fork 2 3 bb9_1278 bb9_1283
theorem cbb9_1277 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 0 11) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 6 1) bb9_1277=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1278,cbb9_1283⟩

end
end KiwiLean.S0047.BaseCert
