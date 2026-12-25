import KiwiLean.S0047.BaseGeo8Join005
import KiwiLean.S0047.BaseGeo8Part007
import KiwiLean.S0047.BaseGeo8Part008
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_1087 : Cover := .fork 0 11 bb8_1088 bb8_1101
theorem cbb8_1087 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) bb8_1087=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1088,cbb8_1101⟩
def bb8_1110 : Cover := .fork 0 17 bb8_1111 bb8_1114
theorem cbb8_1110 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) bb8_1110=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1111,cbb8_1114⟩
def bb8_1086 : Cover := .fork 0 14 bb8_1087 bb8_1110
theorem cbb8_1086 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) bb8_1086=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1087,cbb8_1110⟩
def bb8_1121 : Cover := .fork 0 10 bb8_1122 bb8_1125
theorem cbb8_1121 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 0 12) 1 7) bb8_1121=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1122,cbb8_1125⟩
def bb8_1120 : Cover := .fork 1 7 bb8_1121 bb8_1128
theorem cbb8_1120 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 0 12) bb8_1120=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1121,cbb8_1128⟩
def bb8_1132 : Cover := .fork 0 13 bb8_1133 bb8_1136
theorem cbb8_1132 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 0 14) bb8_1132=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1133,cbb8_1136⟩
def bb8_1131 : Cover := .fork 0 14 bb8_1132 bb8_1139
theorem cbb8_1131 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) 0 13) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) bb8_1131=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1132,cbb8_1139⟩
def bb8_1119 : Cover := .fork 0 12 bb8_1120 bb8_1131
theorem cbb8_1119 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) bb8_1119=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1120,cbb8_1131⟩
def bb8_1085 : Cover := .fork 1 4 bb8_1086 bb8_1119
theorem cbb8_1085 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) bb8_1085=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1086,cbb8_1119⟩
def bb8_1143 : Cover := .fork 6 1 bb8_1144 bb8_1147
theorem cbb8_1143 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) 8 1) bb8_1143=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1144,cbb8_1147⟩
def bb8_1155 : Cover := .fork 12 1 bb8_1156 bb8_1159
theorem cbb8_1155 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 8 2) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) 0 9) bb8_1155=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1156,cbb8_1159⟩
def bb8_1164 : Cover := .fork 1 2 bb8_1165 bb8_1170
theorem cbb8_1164 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 8 2) 10 2) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) bb8_1164=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1165,cbb8_1170⟩
def bb8_1154 : Cover := .fork 0 9 bb8_1155 bb8_1164
theorem cbb8_1154 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 8 2) 10 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) bb8_1154=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1155,cbb8_1164⟩
def bb8_1150 : Cover := .fork 10 1 bb8_1151 bb8_1154
theorem cbb8_1150 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) bb8_1150=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1151,cbb8_1154⟩
def bb8_1142 : Cover := .fork 8 1 bb8_1143 bb8_1150
theorem cbb8_1142 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) bb8_1142=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1143,cbb8_1150⟩
def bb8_1172 : Cover := .fork 1 5 bb8_1173 bb8_1178
theorem cbb8_1172 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 6) bb8_1172=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1173,cbb8_1178⟩
def bb8_1181 : Cover := .fork 6 1 bb8_1182 bb8_1187
theorem cbb8_1181 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 1 5) 1 7) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) bb8_1181=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1182,cbb8_1187⟩
def bb8_1171 : Cover := .fork 1 6 bb8_1172 bb8_1181
theorem cbb8_1171 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) bb8_1171=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1172,cbb8_1181⟩
def bb8_1141 : Cover := .fork 1 4 bb8_1142 bb8_1171
theorem cbb8_1141 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) bb8_1141=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1142,cbb8_1171⟩
def bb8_1191 : Cover := .fork 1 2 bb8_1192 bb8_1195
theorem cbb8_1191 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) 0 12) 1 3) bb8_1191=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1192,cbb8_1195⟩
def bb8_1198 : Cover := .fork 1 5 bb8_1199 bb8_1204
theorem cbb8_1198 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) 0 12) bb8_1198=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1199,cbb8_1204⟩
def bb8_1190 : Cover := .fork 1 3 bb8_1191 bb8_1198
theorem cbb8_1190 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) 0 12) bb8_1190=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1191,cbb8_1198⟩
def bb8_1206 : Cover := .fork 1 2 bb8_1207 bb8_1210
theorem cbb8_1206 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) 1 3) bb8_1206=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1207,cbb8_1210⟩
def bb8_1205 : Cover := .fork 1 3 bb8_1206 bb8_1213
theorem cbb8_1205 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 0 13) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) bb8_1205=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1206,cbb8_1213⟩
def bb8_1189 : Cover := .fork 0 12 bb8_1190 bb8_1205
theorem cbb8_1189 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) bb8_1189=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1190,cbb8_1205⟩
def bb8_1215 : Cover := .fork 1 3 bb8_1216 bb8_1221
theorem cbb8_1215 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 0 14) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 14) bb8_1215=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1216,cbb8_1221⟩
def bb8_1214 : Cover := .fork 0 14 bb8_1215 bb8_1222
theorem cbb8_1214 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 0 14) (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) bb8_1214=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1215,cbb8_1222⟩
def bb8_1188 : Cover := .fork 0 13 bb8_1189 bb8_1214
theorem cbb8_1188 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) bb8_1188=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1189,cbb8_1214⟩
def bb8_1140 : Cover := .fork 0 11 bb8_1141 bb8_1188
theorem cbb8_1140 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) bb8_1140=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1141,cbb8_1188⟩
def bb8_1084 : Cover := .fork 4 1 bb8_1085 bb8_1140
theorem cbb8_1084 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) bb8_1084=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1085,cbb8_1140⟩
def bb8_1228 : Cover := .fork 4 1 bb8_1229 bb8_1232
theorem cbb8_1228 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 3 2) 1 3) 0 13) bb8_1228=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1229,cbb8_1232⟩
def bb8_1227 : Cover := .fork 0 13 bb8_1228 bb8_1235
theorem cbb8_1227 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 3 2) 1 3) bb8_1227=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1228,cbb8_1235⟩
def bb8_1238 : Cover := .fork 0 12 bb8_1239 bb8_1242
theorem cbb8_1238 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 3 2) bb8_1238=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1239,cbb8_1242⟩
def bb8_1226 : Cover := .fork 1 3 bb8_1227 bb8_1238
theorem cbb8_1226 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 3 2) bb8_1226=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1227,cbb8_1238⟩
def bb8_1246 : Cover := .fork 1 3 bb8_1247 bb8_1250
theorem cbb8_1246 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 0 11) bb8_1246=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1247,cbb8_1250⟩
def bb8_1253 : Cover := .fork 0 13 bb8_1254 bb8_1259
theorem cbb8_1253 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 3 3) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) bb8_1253=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1254,cbb8_1259⟩
def bb8_1245 : Cover := .fork 0 11 bb8_1246 bb8_1253
theorem cbb8_1245 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) bb8_1245=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1246,cbb8_1253⟩
def bb8_1225 : Cover := .fork 3 2 bb8_1226 bb8_1245
theorem cbb8_1225 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) bb8_1225=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1226,cbb8_1245⟩
def bb8_1263 : Cover := .fork 0 9 bb8_1264 bb8_1269
theorem cbb8_1263 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 8 1) 7 1) bb8_1263=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1264,cbb8_1269⟩
def bb8_1272 : Cover := .fork 0 9 bb8_1273 bb8_1278
theorem cbb8_1272 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 7 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 8 1) bb8_1272=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1273,cbb8_1278⟩
def bb8_1262 : Cover := .fork 7 1 bb8_1263 bb8_1272
theorem cbb8_1262 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 8 1) bb8_1262=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1263,cbb8_1272⟩
def bb8_1281 : Cover := .fork 4 2 bb8_1282 bb8_1287
theorem cbb8_1281 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 0 9) 1 3) bb8_1281=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1282,cbb8_1287⟩
def bb8_1280 : Cover := .fork 1 3 bb8_1281 bb8_1290
theorem cbb8_1280 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 0 9) bb8_1280=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1281,cbb8_1290⟩
def bb8_1279 : Cover := .fork 0 9 bb8_1280 bb8_1293
theorem cbb8_1279 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) bb8_1279=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1280,cbb8_1293⟩
def bb8_1261 : Cover := .fork 8 1 bb8_1262 bb8_1279
theorem cbb8_1261 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) bb8_1261=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1262,cbb8_1279⟩

end
end KiwiLean.S0047.BaseCert
