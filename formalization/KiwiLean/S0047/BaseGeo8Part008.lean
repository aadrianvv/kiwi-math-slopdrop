import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_1165 : Cover := (.fork 0 10 (.fork 12 1 (.four [2,2,2,2,2,2,2,2,1,1,1,1,1]) (.one [3,2,2,2,2,2,2,2,2,2,2,2,2,1])) (.four [2,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb8_1165 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 8 2) 10 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) 1 2) bb8_1165=true := by decide +kernel
def bb8_1170 : Cover := (.four [2,2,2,2,2,2,2,2,2,1,1,1])
theorem cbb8_1170 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 8 2) 10 2) 0 10) 1 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) bb8_1170=true := by decide +kernel
def bb8_1173 : Cover := (.fork 7 1 (.four [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 9 1 (.four [4,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [3,2,2,2,2,2,2,2,1,1,1,1])))
theorem cbb8_1173 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 6) 1 5) bb8_1173=true := by decide +kernel
def bb8_1178 : Cover := (.fork 7 1 (.four [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb8_1178 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 1 5) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 6) bb8_1178=true := by decide +kernel
def bb8_1182 : Cover := (.fork 5 1 (.fork 1 8 (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [7,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1182 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 1 5) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 6 1) bb8_1182=true := by decide +kernel
def bb8_1187 : Cover := (.four [4,2,2,2,2,2,1,1,1,1,1,1,1])
theorem cbb8_1187 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 1 5) 1 7) 6 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) bb8_1187=true := by decide +kernel
def bb8_1192 : Cover := (.fork 8 1 (.four [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb8_1192 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) 0 12) 1 3) 1 2) bb8_1192=true := by decide +kernel
def bb8_1195 : Cover := (.fork 7 1 (.four [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb8_1195 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) 0 12) 1 3) bb8_1195=true := by decide +kernel
def bb8_1199 : Cover := (.fork 1 4 (.fork 7 1 (.four [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,1,1,1,1,1,1])) (.four [4,2,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1199 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) 0 12) 1 5) bb8_1199=true := by decide +kernel
def bb8_1204 : Cover := (.four [6,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb8_1204 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 1 4) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) 0 12) bb8_1204=true := by decide +kernel
def bb8_1207 : Cover := (.fork 7 1 (.four [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb8_1207 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) 1 3) 1 2) bb8_1207=true := by decide +kernel
def bb8_1210 : Cover := (.fork 7 1 (.four [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb8_1210 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 0 13) 1 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) 1 3) bb8_1210=true := by decide +kernel
def bb8_1213 : Cover := (.four [4,2,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb8_1213 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 0 13) 1 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 13) bb8_1213=true := by decide +kernel
def bb8_1216 : Cover := (.fork 1 2 (.fork 7 1 (.four [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,1,1,1,1,1,1])) (.four [4,2,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1216 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 14) 1 3) bb8_1216=true := by decide +kernel
def bb8_1221 : Cover := (.four [6,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb8_1221 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 0 14) 1 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 14) bb8_1221=true := by decide +kernel
def bb8_1222 : Cover := (.four [4,2,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb8_1222 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 0 12) 0 14) 0 15) (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) bb8_1222=true := by decide +kernel
def bb8_1229 : Cover := (.fork 3 1 (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1229 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 3 2) 1 3) 0 13) 4 1) bb8_1229=true := by decide +kernel
def bb8_1232 : Cover := (.fork 5 1 (.four [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1232 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 3 2) 1 3) 0 13) bb8_1232=true := by decide +kernel
def bb8_1235 : Cover := (.fork 0 15 (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1235 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 3 2) 1 3) bb8_1235=true := by decide +kernel
def bb8_1239 : Cover := (.fork 0 10 (.four [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1239 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 3 2) 0 12) bb8_1239=true := by decide +kernel
def bb8_1242 : Cover := (.fork 0 14 (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1242 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 4) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 3 2) bb8_1242=true := by decide +kernel
def bb8_1247 : Cover := (.fork 4 2 (.four [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1247 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 0 11) 1 3) bb8_1247=true := by decide +kernel
def bb8_1250 : Cover := (.fork 4 2 (.four [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,3,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1250 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 3 3) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 0 11) bb8_1250=true := by decide +kernel
def bb8_1254 : Cover := (.fork 0 12 (.fork 1 3 (.four [5,3,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,3,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [6,3,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1254 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 3 3) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) 0 13) bb8_1254=true := by decide +kernel
def bb8_1259 : Cover := (.four [8,2,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1259 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 3 3) 0 12) 0 14) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 6 1) bb8_1259=true := by decide +kernel
def bb8_1264 : Cover := (.fork 1 3 (.fork 4 2 (.four [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,3,1,1,1,1,1,1,1,1,1,1,1])) (.four [3,3,3,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1264 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 8 1) 7 1) 0 9) bb8_1264=true := by decide +kernel
def bb8_1269 : Cover := (.fork 1 3 (.four [3,3,3,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,3,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1269 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 8 1) 7 1) bb8_1269=true := by decide +kernel
def bb8_1273 : Cover := (.fork 1 3 (.fork 5 2 (.four [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,3,3,1,1,1,1,1,1,1,1])) (.four [3,3,3,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1273 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 7 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 8 1) 0 9) bb8_1273=true := by decide +kernel
def bb8_1278 : Cover := (.four [3,3,3,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1278 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 7 2) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 8 1) bb8_1278=true := by decide +kernel
def bb8_1282 : Cover := (.fork 3 2 (.fork 10 1 (.four [3,2,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [2,2,2,2,2,2,2,2,2,1,1,1])) (.four [2,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb8_1282 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 0 9) 1 3) 4 2) bb8_1282=true := by decide +kernel
def bb8_1287 : Cover := (.fork 5 2 (.four [4,2,2,2,2,2,2,1,1,1,1,1]) (.four [4,3,3,2,2,2,1,1,1,1,1]))
theorem cbb8_1287 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 8 2) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 0 9) 1 3) bb8_1287=true := by decide +kernel
def bb8_1290 : Cover := (.fork 3 2 (.four [2,2,2,2,2,2,2,2,1,1,1,1,1]) (.four [3,3,2,2,2,2,2,1,1,1,1,1]))
theorem cbb8_1290 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 8 2) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) 0 9) bb8_1290=true := by decide +kernel
def bb8_1293 : Cover := (.fork 3 2 (.four [2,2,2,2,2,2,2,2,1,1,1,1,1]) (.four [3,3,2,2,2,2,2,1,1,1,1,1]))
theorem cbb8_1293 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 8 2) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 10) bb8_1293=true := by decide +kernel
def bb8_1297 : Cover := (.fork 1 3 (.fork 4 2 (.four [2,2,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [4,3,3,2,2,1,1,1,1,1,1,1])) (.four [3,3,2,2,2,2,1,1,1,1,1,1,1]))
theorem cbb8_1297 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) 0 11) bb8_1297=true := by decide +kernel
def bb8_1302 : Cover := (.four [3,3,2,2,2,2,1,1,1,1,1,1,1])
theorem cbb8_1302 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 0 11) 0 12) (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) bb8_1302=true := by decide +kernel
def bb8_1308 : Cover := (.fork 3 2 (.four [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1308 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) 6 1) 0 9) 1 5) bb8_1308=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
