import KiwiLean.S0047.BaseGeo8Part008
import KiwiLean.S0047.BaseSigned6_000
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_003
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_007
import KiwiLean.S0047.BaseSigned6_009
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.BaseSigned6_015
import KiwiLean.S0047.BaseSigned7_001
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb8_1165 : Supported 6 bb8_1165 := ⟨⟨(fun | true=>bs6_0014 | false=>bs6_0015),(fun | true=>bs7_0048 | false=>bs7_0049)⟩,(fun | true=>bs6_0016 | false=>bs6_0017)⟩
theorem sbb8_1170 : Supported 6 bb8_1170 := (fun | true=>bs6_0016 | false=>bs6_0017)
theorem sbb8_1173 : Supported 6 bb8_1173 := ⟨(fun | true=>bs6_0022 | false=>bs6_0023),⟨(fun | true=>bs6_0082 | false=>bs6_0083),(fun | true=>bs6_0032 | false=>bs6_0033)⟩⟩
theorem sbb8_1178 : Supported 6 bb8_1178 := ⟨(fun | true=>bs6_0078 | false=>bs6_0079),(fun | true=>bs6_0030 | false=>bs6_0031)⟩
theorem sbb8_1182 : Supported 6 bb8_1182 := ⟨⟨(fun | true=>bs6_0357 | false=>bs6_0358),(fun | true=>bs6_0552 | false=>bs6_0553)⟩,(fun | true=>bs6_0359 | false=>bs6_0360)⟩
theorem sbb8_1187 : Supported 6 bb8_1187 := (fun | true=>bs6_0084 | false=>bs6_0085)
theorem sbb8_1192 : Supported 6 bb8_1192 := ⟨(fun | true=>bs6_0006 | false=>bs6_0007),(fun | true=>bs6_0014 | false=>bs6_0015)⟩
theorem sbb8_1195 : Supported 6 bb8_1195 := ⟨(fun | true=>bs6_0078 | false=>bs6_0079),(fun | true=>bs6_0030 | false=>bs6_0031)⟩
theorem sbb8_1199 : Supported 6 bb8_1199 := ⟨⟨(fun | true=>bs6_0156 | false=>bs6_0157),(fun | true=>bs6_0162 | false=>bs6_0163)⟩,(fun | true=>bs6_0082 | false=>bs6_0083)⟩
theorem sbb8_1204 : Supported 6 bb8_1204 := (fun | true=>bs6_0269 | false=>bs6_0270)
theorem sbb8_1207 : Supported 6 bb8_1207 := ⟨(fun | true=>bs6_0078 | false=>bs6_0079),(fun | true=>bs6_0030 | false=>bs6_0031)⟩
theorem sbb8_1210 : Supported 6 bb8_1210 := ⟨(fun | true=>bs6_0156 | false=>bs6_0157),(fun | true=>bs6_0162 | false=>bs6_0163)⟩
theorem sbb8_1213 : Supported 6 bb8_1213 := (fun | true=>bs6_0082 | false=>bs6_0083)
theorem sbb8_1216 : Supported 6 bb8_1216 := ⟨⟨(fun | true=>bs6_0156 | false=>bs6_0157),(fun | true=>bs6_0162 | false=>bs6_0163)⟩,(fun | true=>bs6_0082 | false=>bs6_0083)⟩
theorem sbb8_1221 : Supported 6 bb8_1221 := (fun | true=>bs6_0269 | false=>bs6_0270)
theorem sbb8_1222 : Supported 6 bb8_1222 := (fun | true=>bs6_0082 | false=>bs6_0083)
theorem sbb8_1229 : Supported 6 bb8_1229 := ⟨(fun | true=>bs6_0000 | false=>bs6_0001),(fun | true=>bs6_0018 | false=>bs6_0019)⟩
theorem sbb8_1232 : Supported 6 bb8_1232 := ⟨(fun | true=>bs6_0074 | false=>bs6_0075),(fun | true=>bs6_0076 | false=>bs6_0077)⟩
theorem sbb8_1235 : Supported 6 bb8_1235 := ⟨(fun | true=>bs6_0265 | false=>bs6_0266),(fun | true=>bs6_0452 | false=>bs6_0453)⟩
theorem sbb8_1239 : Supported 6 bb8_1239 := ⟨(fun | true=>bs6_0002 | false=>bs6_0003),(fun | true=>bs6_0076 | false=>bs6_0077)⟩
theorem sbb8_1242 : Supported 6 bb8_1242 := ⟨(fun | true=>bs6_0265 | false=>bs6_0266),(fun | true=>bs6_0452 | false=>bs6_0453)⟩
theorem sbb8_1247 : Supported 6 bb8_1247 := ⟨(fun | true=>bs6_0020 | false=>bs6_0021),(fun | true=>bs6_0092 | false=>bs6_0093)⟩
theorem sbb8_1250 : Supported 6 bb8_1250 := ⟨(fun | true=>bs6_0076 | false=>bs6_0077),(fun | true=>bs6_0170 | false=>bs6_0171)⟩
theorem sbb8_1254 : Supported 6 bb8_1254 := ⟨⟨(fun | true=>bs6_0170 | false=>bs6_0171),(fun | true=>bs6_0275 | false=>bs6_0276)⟩,(fun | true=>bs6_0275 | false=>bs6_0276)⟩
theorem sbb8_1259 : Supported 6 bb8_1259 := (fun | true=>bs6_0452 | false=>bs6_0453)
theorem sbb8_1264 : Supported 6 bb8_1264 := ⟨⟨(fun | true=>bs6_0078 | false=>bs6_0079),(fun | true=>bs6_0106 | false=>bs6_0107)⟩,(fun | true=>bs6_0052 | false=>bs6_0053)⟩
theorem sbb8_1269 : Supported 6 bb8_1269 := ⟨(fun | true=>bs6_0052 | false=>bs6_0053),(fun | true=>bs6_0106 | false=>bs6_0107)⟩
theorem sbb8_1273 : Supported 6 bb8_1273 := ⟨⟨(fun | true=>bs6_0080 | false=>bs6_0081),(fun | true=>bs6_0116 | false=>bs6_0117)⟩,(fun | true=>bs6_0054 | false=>bs6_0055)⟩
theorem sbb8_1278 : Supported 6 bb8_1278 := (fun | true=>bs6_0054 | false=>bs6_0055)
theorem sbb8_1282 : Supported 6 bb8_1282 := ⟨⟨(fun | true=>bs6_0028 | false=>bs6_0029),(fun | true=>bs6_0016 | false=>bs6_0017)⟩,(fun | true=>bs6_0014 | false=>bs6_0015)⟩
theorem sbb8_1287 : Supported 6 bb8_1287 := ⟨(fun | true=>bs6_0086 | false=>bs6_0087),(fun | true=>bs6_0112 | false=>bs6_0113)⟩
theorem sbb8_1290 : Supported 6 bb8_1290 := ⟨(fun | true=>bs6_0014 | false=>bs6_0015),(fun | true=>bs6_0046 | false=>bs6_0047)⟩
theorem sbb8_1293 : Supported 6 bb8_1293 := ⟨(fun | true=>bs6_0014 | false=>bs6_0015),(fun | true=>bs6_0046 | false=>bs6_0047)⟩
theorem sbb8_1297 : Supported 6 bb8_1297 := ⟨⟨(fun | true=>bs6_0012 | false=>bs6_0013),(fun | true=>bs6_0110 | false=>bs6_0111)⟩,(fun | true=>bs6_0044 | false=>bs6_0045)⟩
theorem sbb8_1302 : Supported 6 bb8_1302 := (fun | true=>bs6_0044 | false=>bs6_0045)
theorem sbb8_1308 : Supported 6 bb8_1308 := ⟨(fun | true=>bs6_0020 | false=>bs6_0021),(fun | true=>bs6_0092 | false=>bs6_0093)⟩

end
end KiwiLean.S0047.BaseCert
