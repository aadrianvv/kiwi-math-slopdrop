import KiwiLean.S0047.BaseGeo9Join006
import KiwiLean.S0047.BaseGeo9Part008
import KiwiLean.S0047.BaseGeo9Part009
import KiwiLean.S0047.BaseGeo9Part010
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1263 : Cover := .fork 0 13 bb9_1264 bb9_1277
theorem cbb9_1263 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 6 1) bb9_1263=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1264,cbb9_1277⟩
def bb9_1239 : Cover := .fork 0 10 bb9_1240 bb9_1263
theorem cbb9_1239 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 6 1) bb9_1239=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1240,cbb9_1263⟩
def bb9_1286 : Cover := .fork 25 0 bb9_1287 bb9_1288
theorem cbb9_1286 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 4 2) 0 10) bb9_1286=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1287,cbb9_1288⟩
def bb9_1293 : Cover := .fork 0 13 bb9_1294 bb9_1299
theorem cbb9_1293 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 6 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 4 2) bb9_1293=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1294,cbb9_1299⟩
def bb9_1285 : Cover := .fork 0 10 bb9_1286 bb9_1293
theorem cbb9_1285 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 4 2) bb9_1285=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1286,cbb9_1293⟩
def bb9_1301 : Cover := .fork 0 7 bb9_1302 bb9_1303
theorem cbb9_1301 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 6 2) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) 0 9) bb9_1301=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1302,cbb9_1303⟩
def bb9_1308 : Cover := .fork 0 11 bb9_1309 bb9_1314
theorem cbb9_1308 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 6 2) 4 3) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) bb9_1308=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1309,cbb9_1314⟩
def bb9_1300 : Cover := .fork 0 9 bb9_1301 bb9_1308
theorem cbb9_1300 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 6 2) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) bb9_1300=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1301,cbb9_1308⟩
def bb9_1284 : Cover := .fork 4 2 bb9_1285 bb9_1300
theorem cbb9_1284 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) bb9_1284=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1285,cbb9_1300⟩
def bb9_1238 : Cover := .fork 6 1 bb9_1239 bb9_1284
theorem cbb9_1238 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) bb9_1238=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1239,cbb9_1284⟩
def bb9_1166 : Cover := .fork 5 1 bb9_1167 bb9_1238
theorem cbb9_1166 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 1 6) bb9_1166=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1167,cbb9_1238⟩
def bb9_1320 : Cover := .fork 2 2 bb9_1321 bb9_1326
theorem cbb9_1320 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) 4 1) 0 12) 0 9) 2 4) bb9_1320=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1321,cbb9_1326⟩
def bb9_1319 : Cover := .fork 2 4 bb9_1320 bb9_1327
theorem cbb9_1319 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) 4 1) 0 12) 0 9) bb9_1319=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1320,cbb9_1327⟩
def bb9_1330 : Cover := .fork 2 4 bb9_1331 bb9_1334
theorem cbb9_1330 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) 4 1) 0 12) bb9_1330=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1331,cbb9_1334⟩
def bb9_1318 : Cover := .fork 0 9 bb9_1319 bb9_1330
theorem cbb9_1318 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) 4 1) 0 12) bb9_1318=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1319,cbb9_1330⟩
def bb9_1338 : Cover := .fork 0 16 bb9_1339 bb9_1342
theorem cbb9_1338 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) 4 1) 2 3) bb9_1338=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1339,cbb9_1342⟩
def bb9_1345 : Cover := .fork 3 1 bb9_1346 bb9_1351
theorem cbb9_1345 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 0 13) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) 4 1) bb9_1345=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1346,cbb9_1351⟩
def bb9_1337 : Cover := .fork 2 3 bb9_1338 bb9_1345
theorem cbb9_1337 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) 4 1) bb9_1337=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1338,cbb9_1345⟩
def bb9_1317 : Cover := .fork 0 12 bb9_1318 bb9_1337
theorem cbb9_1317 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) 4 1) bb9_1317=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1318,cbb9_1337⟩
def bb9_1361 : Cover := .fork 0 8 bb9_1362 bb9_1365
theorem cbb9_1361 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 4 2) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) 0 11) bb9_1361=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1362,cbb9_1365⟩
def bb9_1355 : Cover := .fork 2 4 bb9_1356 bb9_1361
theorem cbb9_1355 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) 0 11) bb9_1355=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1356,cbb9_1361⟩
def bb9_1374 : Cover := .fork 0 13 bb9_1375 bb9_1380
theorem cbb9_1374 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 4 2) 0 12) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) bb9_1374=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1375,cbb9_1380⟩
def bb9_1368 : Cover := .fork 2 3 bb9_1369 bb9_1374
theorem cbb9_1368 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 4 2) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) bb9_1368=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1369,cbb9_1374⟩
def bb9_1354 : Cover := .fork 0 11 bb9_1355 bb9_1368
theorem cbb9_1354 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) bb9_1354=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1355,cbb9_1368⟩
def bb9_1316 : Cover := .fork 4 1 bb9_1317 bb9_1354
theorem cbb9_1316 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 3 2) bb9_1316=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1317,cbb9_1354⟩
def bb9_1386 : Cover := .fork 2 3 bb9_1387 bb9_1390
theorem cbb9_1386 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 2 4) 0 10) 0 9) bb9_1386=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1387,cbb9_1390⟩
def bb9_1393 : Cover := .fork 2 3 bb9_1394 bb9_1397
theorem cbb9_1393 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 2 4) 0 10) bb9_1393=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1394,cbb9_1397⟩
def bb9_1385 : Cover := .fork 0 9 bb9_1386 bb9_1393
theorem cbb9_1385 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 2 4) 0 10) bb9_1385=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1386,cbb9_1393⟩
def bb9_1383 : Cover := .fork 0 8 bb9_1384 bb9_1385
theorem cbb9_1383 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 2 4) 0 10) bb9_1383=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1384,cbb9_1385⟩
def bb9_1402 : Cover := .fork 2 3 bb9_1403 bb9_1406
theorem cbb9_1402 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 2 4) 4 2) 0 13) bb9_1402=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1403,cbb9_1406⟩
def bb9_1401 : Cover := .fork 0 13 bb9_1402 bb9_1409
theorem cbb9_1401 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 2 4) 4 2) bb9_1401=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1402,cbb9_1409⟩
def bb9_1410 : Cover := .fork 0 12 bb9_1411 bb9_1416
theorem cbb9_1410 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 0 11) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 2 4) bb9_1410=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1411,cbb9_1416⟩
def bb9_1400 : Cover := .fork 4 2 bb9_1401 bb9_1410
theorem cbb9_1400 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 2 4) bb9_1400=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1401,cbb9_1410⟩
def bb9_1382 : Cover := .fork 0 10 bb9_1383 bb9_1400
theorem cbb9_1382 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 2 4) bb9_1382=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1383,cbb9_1400⟩
def bb9_1420 : Cover := .fork 0 7 bb9_1421 bb9_1424
theorem cbb9_1420 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 4 2) 0 10) 0 8) bb9_1420=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1421,cbb9_1424⟩
def bb9_1427 : Cover := .fork 0 9 bb9_1428 bb9_1431
theorem cbb9_1427 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 4 2) 0 10) bb9_1427=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1428,cbb9_1431⟩
def bb9_1419 : Cover := .fork 0 8 bb9_1420 bb9_1427
theorem cbb9_1419 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 4 2) 0 10) bb9_1419=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1420,cbb9_1427⟩
def bb9_1434 : Cover := .fork 0 12 bb9_1435 bb9_1440
theorem cbb9_1434 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 4 2) bb9_1434=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1435,cbb9_1440⟩
def bb9_1418 : Cover := .fork 0 10 bb9_1419 bb9_1434
theorem cbb9_1418 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 4 2) bb9_1418=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1419,cbb9_1434⟩
def bb9_1442 : Cover := .fork 5 2 bb9_1443 bb9_1446
theorem cbb9_1442 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) 0 9) bb9_1442=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1443,cbb9_1446⟩
def bb9_1441 : Cover := .fork 0 9 bb9_1442 bb9_1449
theorem cbb9_1441 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) bb9_1441=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1442,cbb9_1449⟩
def bb9_1417 : Cover := .fork 4 2 bb9_1418 bb9_1441
theorem cbb9_1417 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) bb9_1417=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1418,cbb9_1441⟩
def bb9_1381 : Cover := .fork 2 4 bb9_1382 bb9_1417
theorem cbb9_1381 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) bb9_1381=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1382,cbb9_1417⟩
def bb9_1315 : Cover := .fork 3 2 bb9_1316 bb9_1381
theorem cbb9_1315 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) 1 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) bb9_1315=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1316,cbb9_1381⟩
def bb9_1165 : Cover := .fork 1 6 bb9_1166 bb9_1315
theorem cbb9_1165 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 3 3) bb9_1165=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1166,cbb9_1315⟩

end
end KiwiLean.S0047.BaseCert
