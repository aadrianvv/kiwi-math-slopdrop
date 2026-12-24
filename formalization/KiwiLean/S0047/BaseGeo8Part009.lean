import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_1311 : Cover := (.fork 3 2 (.four [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,3,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1311 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) 6 1) 0 9) bb8_1311=true := by decide +kernel
def bb8_1315 : Cover := (.fork 3 2 (.four [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,3,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1315 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) 6 1) 1 5) bb8_1315=true := by decide +kernel
def bb8_1318 : Cover := (.fork 3 2 (.four [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,3,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1318 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 0 10) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) 6 1) bb8_1318=true := by decide +kernel
def bb8_1322 : Cover := (.fork 1 5 (.fork 4 2 (.four [2,2,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [4,3,3,2,2,1,1,1,1,1,1,1])) (.four [3,3,2,2,2,2,1,1,1,1,1,1,1]))
theorem cbb8_1322 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) 0 9) bb8_1322=true := by decide +kernel
def bb8_1327 : Cover := (.four [3,3,2,2,2,2,1,1,1,1,1,1,1])
theorem cbb8_1327 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 6 2) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) bb8_1327=true := by decide +kernel
def bb8_1330 : Cover := (.fork 5 1 (.four [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb8_1330 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 3 2) 0 9) bb8_1330=true := by decide +kernel
def bb8_1333 : Cover := (.fork 4 1 (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1333 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 1 7) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 3 2) bb8_1333=true := by decide +kernel
def bb8_1336 : Cover := (.four [4,3,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1336 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 1 7) 3 3) (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) bb8_1336=true := by decide +kernel
def bb8_1340 : Cover := (.fork 1 7 (.four [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1340 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 4 1) 0 12) 0 11) bb8_1340=true := by decide +kernel
def bb8_1343 : Cover := (.fork 1 6 (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1343 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 0 11) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 4 1) 0 12) bb8_1343=true := by decide +kernel
def bb8_1346 : Cover := (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1346 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 0 11) 0 13) (upperCut (upperCut (fun _=>tri 8) 2 3) 4 1) bb8_1346=true := by decide +kernel
def bb8_1347 : Cover := (.four [3,3,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb8_1347 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 0 11) 4 2) (upperCut (fun _=>tri 8) 2 3) bb8_1347=true := by decide +kernel
def bb8_1351 : Cover := (.fork 6 1 (.four [9,4,3,1,1,1,1,1]) (.fork 8 1 (.four [9,4,2,2,1,1,1,1]) (.four [5,3,3,2,2,2,2,2])))
theorem cbb8_1351 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) 4 2) bb8_1351=true := by decide +kernel
def bb8_1359 : Cover := (.fork 1 4 (.four [5,3,3,3,2,2,2,1]) (.fork 8 1 (.four [9,4,2,2,1,1,1,1]) (.four [5,3,3,3,2,2,2,1])))
theorem cbb8_1359 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) 5 2) 1 5) 0 11) bb8_1359=true := by decide +kernel
def bb8_1364 : Cover := (.four [10,2,2,2,2,1,1,1])
theorem cbb8_1364 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 4 3) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) 5 2) 1 5) bb8_1364=true := by decide +kernel
def bb8_1366 : Cover := (.fork 0 10 (.fork 0 9 (.four [9,2,2,2,2,2,1,1]) (.four [10,2,2,2,2,1,1,1])) (.four [11,2,2,2,1,1,1,1]))
theorem cbb8_1366 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 4 3) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) 5 2) 3 3) bb8_1366=true := by decide +kernel
def bb8_1371 : Cover := (.four [9,3,2,2,2,1,1,1])
theorem cbb8_1371 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 4 3) 1 6) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) 5 2) bb8_1371=true := by decide +kernel
def bb8_1372 : Cover := (.fork 3 3 (.fork 7 1 (.four [9,4,3,1,1,1,1,1]) (.four [5,3,3,3,2,2,2,1])) (.four [5,4,3,3,2,2,1,1]))
theorem cbb8_1372 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 4 3) 5 3) (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) bb8_1372=true := by decide +kernel
def bb8_1382 : Cover := (.fork 0 9 (.four [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1382 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) 4 1) 0 12) 0 10) bb8_1382=true := by decide +kernel
def bb8_1385 : Cover := (.fork 0 11 (.four [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1385 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) 4 1) 0 12) bb8_1385=true := by decide +kernel
def bb8_1388 : Cover := (.fork 0 14 (.fork 0 13 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1388 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) 4 1) bb8_1388=true := by decide +kernel
def bb8_1395 : Cover := (.fork 3 3 (.four [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1395 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) 0 11) 1 4) bb8_1395=true := by decide +kernel
def bb8_1398 : Cover := (.fork 3 3 (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1398 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 4 2) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) 0 11) bb8_1398=true := by decide +kernel
def bb8_1401 : Cover := (.four [9,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1401 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 4 2) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) bb8_1401=true := by decide +kernel
def bb8_1406 : Cover := (.fork 3 3 (.four [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1406 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) 0 9) 1 7) 1 6) bb8_1406=true := by decide +kernel
def bb8_1409 : Cover := (.fork 3 3 (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1409 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) 0 9) 1 7) bb8_1409=true := by decide +kernel
def bb8_1412 : Cover := (.fork 1 8 (.fork 4 1 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,2,1,1,1,1,1,1,1,1,1,1])) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1412 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) 0 9) bb8_1412=true := by decide +kernel
def bb8_1419 : Cover := (.fork 3 3 (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1419 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) 1 7) 1 6) bb8_1419=true := by decide +kernel
def bb8_1422 : Cover := (.fork 4 1 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1422 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) 0 10) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) 1 7) bb8_1422=true := by decide +kernel
def bb8_1425 : Cover := (.four [9,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1425 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) 0 10) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) bb8_1425=true := by decide +kernel
def bb8_1427 : Cover := (.fork 3 2 (.fork 1 7 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1427 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 11) bb8_1427=true := by decide +kernel
def bb8_1432 : Cover := (.four [9,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1432 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) 0 11) 0 12) (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) bb8_1432=true := by decide +kernel
def bb8_1437 : Cover := (.fork 8 1 (.four [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,2,2,2,2,2,2,2,1,1,1,1]))
theorem cbb8_1437 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 1 4) 4 2) 0 10) 0 9) bb8_1437=true := by decide +kernel
def bb8_1440 : Cover := (.fork 3 2 (.fork 8 1 (.four [5,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,2,1,1,1,1])) (.four [4,2,2,2,2,2,1,1,1,1,1,1,1]))
theorem cbb8_1440 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 1 4) 4 2) 0 10) bb8_1440=true := by decide +kernel
def bb8_1445 : Cover := (.four [4,2,2,2,2,2,1,1,1,1,1,1,1])
theorem cbb8_1445 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 1 4) 4 2) bb8_1445=true := by decide +kernel
def bb8_1447 : Cover := (.fork 5 2 (.four [4,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [4,3,3,2,2,1,1,1,1,1,1,1]))
theorem cbb8_1447 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 1 4) 3 3) bb8_1447=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
