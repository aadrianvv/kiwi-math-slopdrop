import KiwiLean.S0047.BaseGeo8Join005
import KiwiLean.S0047.BaseGeo8Join006
import KiwiLean.S0047.BaseGeo8Part008
import KiwiLean.S0047.BaseGeo8Part009
import KiwiLean.S0047.BaseGeo8Part010
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_1296 : Cover := .fork 0 11 bb8_1297 bb8_1302
theorem cbb8_1296 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) 0 11) (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) bb8_1296=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1297,cbb8_1302⟩
def bb8_1260 : Cover := .fork 0 10 bb8_1261 bb8_1296
theorem cbb8_1260 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 6 2) (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) bb8_1260=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1261,cbb8_1296⟩
def bb8_1224 : Cover := .fork 6 1 bb8_1225 bb8_1260
theorem cbb8_1224 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) (upperCut (upperCut (fun _=>tri 8) 2 3) 1 4) bb8_1224=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1225,cbb8_1260⟩
def bb8_1307 : Cover := .fork 1 5 bb8_1308 bb8_1311
theorem cbb8_1307 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) 6 1) 0 9) bb8_1307=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1308,cbb8_1311⟩
def bb8_1314 : Cover := .fork 1 5 bb8_1315 bb8_1318
theorem cbb8_1314 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) 6 1) bb8_1314=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1315,cbb8_1318⟩
def bb8_1306 : Cover := .fork 0 9 bb8_1307 bb8_1314
theorem cbb8_1306 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) 6 1) bb8_1306=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1307,cbb8_1314⟩
def bb8_1321 : Cover := .fork 0 9 bb8_1322 bb8_1327
theorem cbb8_1321 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 6 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) bb8_1321=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1322,cbb8_1327⟩
def bb8_1305 : Cover := .fork 6 1 bb8_1306 bb8_1321
theorem cbb8_1305 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 1 6) bb8_1305=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1306,cbb8_1321⟩
def bb8_1329 : Cover := .fork 0 9 bb8_1330 bb8_1333
theorem cbb8_1329 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 1 7) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) 3 2) bb8_1329=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1330,cbb8_1333⟩
def bb8_1328 : Cover := .fork 3 2 bb8_1329 bb8_1336
theorem cbb8_1328 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 1 7) (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) bb8_1328=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1329,cbb8_1336⟩
def bb8_1304 : Cover := .fork 1 6 bb8_1305 bb8_1328
theorem cbb8_1304 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) (upperCut (upperCut (fun _=>tri 8) 2 3) 0 10) bb8_1304=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1305,cbb8_1328⟩
def bb8_1339 : Cover := .fork 0 11 bb8_1340 bb8_1343
theorem cbb8_1339 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 4 1) 0 12) bb8_1339=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1340,cbb8_1343⟩
def bb8_1338 : Cover := .fork 0 12 bb8_1339 bb8_1346
theorem cbb8_1338 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 0 11) (upperCut (upperCut (fun _=>tri 8) 2 3) 4 1) bb8_1338=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1339,cbb8_1346⟩
def bb8_1337 : Cover := .fork 4 1 bb8_1338 bb8_1347
theorem cbb8_1337 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) 0 11) (upperCut (fun _=>tri 8) 2 3) bb8_1337=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1338,cbb8_1347⟩
def bb8_1303 : Cover := .fork 0 10 bb8_1304 bb8_1337
theorem cbb8_1303 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) 1 5) (upperCut (fun _=>tri 8) 2 3) bb8_1303=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1304,cbb8_1337⟩
def bb8_1223 : Cover := .fork 1 4 bb8_1224 bb8_1303
theorem cbb8_1223 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 2 3) (upperCut (fun _=>tri 8) 2 3) bb8_1223=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1224,cbb8_1303⟩
def bb8_1083 : Cover := .fork 2 2 bb8_1084 bb8_1223
theorem cbb8_1083 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) (upperCut (fun _=>tri 8) 2 3) bb8_1083=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1084,cbb8_1223⟩
def bb8_0975 : Cover := .fork 13 0 bb8_0976 bb8_1083
theorem cbb8_0975 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 9) (upperCut (fun _=>tri 8) 2 3) bb8_0975=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0976,cbb8_1083⟩
def bb8_1358 : Cover := .fork 0 11 bb8_1359 bb8_1364
theorem cbb8_1358 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) 5 2) 1 5) bb8_1358=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1359,cbb8_1364⟩
def bb8_1365 : Cover := .fork 3 3 bb8_1366 bb8_1371
theorem cbb8_1365 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 4 3) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) 5 2) bb8_1365=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1366,cbb8_1371⟩
def bb8_1357 : Cover := .fork 1 5 bb8_1358 bb8_1365
theorem cbb8_1357 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) 5 2) bb8_1357=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1358,cbb8_1365⟩
def bb8_1356 : Cover := .fork 5 2 bb8_1357 bb8_1372
theorem cbb8_1356 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 4 3) (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) bb8_1356=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1357,cbb8_1372⟩
def bb8_1350 : Cover := .fork 4 2 bb8_1351 bb8_1356
theorem cbb8_1350 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) (upperCut (upperCut (fun _=>tri 8) 2 4) 12 0) bb8_1350=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1351,cbb8_1356⟩
def bb8_1381 : Cover := .fork 0 10 bb8_1382 bb8_1385
theorem cbb8_1381 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) 4 1) 0 12) bb8_1381=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1382,cbb8_1385⟩
def bb8_1380 : Cover := .fork 0 12 bb8_1381 bb8_1388
theorem cbb8_1380 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) 4 1) bb8_1380=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1381,cbb8_1388⟩
def bb8_1394 : Cover := .fork 1 4 bb8_1395 bb8_1398
theorem cbb8_1394 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) 0 11) bb8_1394=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1395,cbb8_1398⟩
def bb8_1393 : Cover := .fork 0 11 bb8_1394 bb8_1401
theorem cbb8_1393 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 4 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) bb8_1393=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1394,cbb8_1401⟩
def bb8_1379 : Cover := .fork 4 1 bb8_1380 bb8_1393
theorem cbb8_1379 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 1 5) bb8_1379=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1380,cbb8_1393⟩
def bb8_1405 : Cover := .fork 1 6 bb8_1406 bb8_1409
theorem cbb8_1405 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) 0 9) 1 7) bb8_1405=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1406,cbb8_1409⟩
def bb8_1404 : Cover := .fork 1 7 bb8_1405 bb8_1412
theorem cbb8_1404 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) 0 9) bb8_1404=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1405,cbb8_1412⟩
def bb8_1418 : Cover := .fork 1 6 bb8_1419 bb8_1422
theorem cbb8_1418 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) 1 7) bb8_1418=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1419,cbb8_1422⟩
def bb8_1417 : Cover := .fork 1 7 bb8_1418 bb8_1425
theorem cbb8_1417 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) bb8_1417=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1418,cbb8_1425⟩
def bb8_1403 : Cover := .fork 0 9 bb8_1404 bb8_1417
theorem cbb8_1403 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) 0 10) bb8_1403=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1404,cbb8_1417⟩
def bb8_1426 : Cover := .fork 0 11 bb8_1427 bb8_1432
theorem cbb8_1426 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) 0 11) (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) bb8_1426=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1427,cbb8_1432⟩
def bb8_1402 : Cover := .fork 0 10 bb8_1403 bb8_1426
theorem cbb8_1402 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 1 6) (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) bb8_1402=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1403,cbb8_1426⟩
def bb8_1378 : Cover := .fork 1 5 bb8_1379 bb8_1402
theorem cbb8_1378 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) (upperCut (upperCut (fun _=>tri 8) 2 4) 5 1) bb8_1378=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1379,cbb8_1402⟩
def bb8_1436 : Cover := .fork 0 9 bb8_1437 bb8_1440
theorem cbb8_1436 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 1 4) 4 2) 0 10) bb8_1436=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1437,cbb8_1440⟩
def bb8_1435 : Cover := .fork 0 10 bb8_1436 bb8_1445
theorem cbb8_1435 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 1 4) 4 2) bb8_1435=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1436,cbb8_1445⟩
def bb8_1446 : Cover := .fork 3 3 bb8_1447 bb8_1450
theorem cbb8_1446 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 4 3) (upperCut (upperCut (fun _=>tri 8) 2 4) 1 4) bb8_1446=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1447,cbb8_1450⟩
def bb8_1434 : Cover := .fork 4 2 bb8_1435 bb8_1446
theorem cbb8_1434 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) (upperCut (upperCut (fun _=>tri 8) 2 4) 1 4) bb8_1434=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1435,cbb8_1446⟩
def bb8_1457 : Cover := .fork 4 2 bb8_1458 bb8_1463
theorem cbb8_1457 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 4) 1 5) 0 9) bb8_1457=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1458,cbb8_1463⟩
def bb8_1456 : Cover := .fork 0 9 bb8_1457 bb8_1464
theorem cbb8_1456 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 1 5) (upperCut (upperCut (fun _=>tri 8) 2 4) 1 5) bb8_1456=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1457,cbb8_1464⟩
def bb8_1469 : Cover := .fork 0 9 bb8_1470 bb8_1475
theorem cbb8_1469 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 1 5) 1 6) (upperCut (fun _=>tri 8) 2 4) bb8_1469=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1470,cbb8_1475⟩
def bb8_1455 : Cover := .fork 1 5 bb8_1456 bb8_1469
theorem cbb8_1455 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) 1 5) (upperCut (fun _=>tri 8) 2 4) bb8_1455=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1456,cbb8_1469⟩
def bb8_1433 : Cover := .fork 1 4 bb8_1434 bb8_1455
theorem cbb8_1433 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 12 1) 5 2) (upperCut (fun _=>tri 8) 2 4) bb8_1433=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1434,cbb8_1455⟩

end
end KiwiLean.S0047.BaseCert
