import KiwiLean.S0047.BaseGeo9Join000
import KiwiLean.S0047.BaseGeo9Join001
import KiwiLean.S0047.BaseGeo9Part002
import KiwiLean.S0047.BaseGeo9Part003
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0356 : Cover := .fork 1 8 bb9_0357 bb9_0364
theorem cbb9_0356 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 6 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 2 6) 7 0) bb9_0356=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0357,cbb9_0364⟩
def bb9_0350 : Cover := .fork 6 0 bb9_0351 bb9_0356
theorem cbb9_0350 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 2 6) 7 0) bb9_0350=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0351,cbb9_0356⟩
def bb9_0349 : Cover := .fork 7 0 bb9_0350 bb9_0365
theorem cbb9_0349 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 0 14) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 2 6) bb9_0349=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0350,cbb9_0365⟩
def bb9_0378 : Cover := .fork 1 13 bb9_0379 bb9_0382
theorem cbb9_0378 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 1 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) 3 5) bb9_0378=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0379,cbb9_0382⟩
def bb9_0372 : Cover := .fork 1 12 bb9_0373 bb9_0378
theorem cbb9_0372 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) 3 5) bb9_0372=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0373,cbb9_0378⟩
def bb9_0386 : Cover := .fork 1 12 bb9_0387 bb9_0392
theorem cbb9_0386 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) 4 1) bb9_0386=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0387,cbb9_0392⟩
def bb9_0385 : Cover := .fork 4 1 bb9_0386 bb9_0397
theorem cbb9_0385 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) bb9_0385=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0386,cbb9_0397⟩
def bb9_0371 : Cover := .fork 3 5 bb9_0372 bb9_0385
theorem cbb9_0371 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) bb9_0371=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0372,cbb9_0385⟩
def bb9_0401 : Cover := .fork 1 11 bb9_0402 bb9_0407
theorem cbb9_0401 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 3 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 7) bb9_0401=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0402,cbb9_0407⟩
def bb9_0400 : Cover := .fork 3 7 bb9_0401 bb9_0410
theorem cbb9_0400 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 3 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) bb9_0400=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0401,cbb9_0410⟩
def bb9_0370 : Cover := .fork 3 6 bb9_0371 bb9_0400
theorem cbb9_0370 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) bb9_0370=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0371,cbb9_0400⟩
def bb9_0369 : Cover := .fork 0 14 bb9_0370 bb9_0413
theorem cbb9_0369 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) bb9_0369=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0370,cbb9_0413⟩
def bb9_0368 : Cover := .fork 4 2 bb9_0369 bb9_0416
theorem cbb9_0368 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) bb9_0368=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0369,cbb9_0416⟩
def bb9_0367 : Cover := .fork 5 1 bb9_0368 bb9_0419
theorem cbb9_0367 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) bb9_0367=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0368,cbb9_0419⟩
def bb9_0366 : Cover := .fork 0 15 bb9_0367 bb9_0420
theorem cbb9_0366 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) bb9_0366=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0367,cbb9_0420⟩
def bb9_0348 : Cover := .fork 2 6 bb9_0349 bb9_0366
theorem cbb9_0348 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 0 14) (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) bb9_0348=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0349,cbb9_0366⟩
def bb9_0136 : Cover := .fork 0 13 bb9_0137 bb9_0348
theorem cbb9_0136 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 3 5) (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) bb9_0136=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0137,cbb9_0348⟩
def bb9_0002 : Cover := .fork 3 4 bb9_0003 bb9_0136
theorem cbb9_0002 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) bb9_0002=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0003,cbb9_0136⟩
def bb9_0436 : Cover := .fork 0 9 bb9_0437 bb9_0442
theorem cbb9_0436 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 6 1) 1 6) bb9_0436=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0437,cbb9_0442⟩
def bb9_0435 : Cover := .fork 1 6 bb9_0436 bb9_0443
theorem cbb9_0435 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 6 1) bb9_0435=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0436,cbb9_0443⟩
def bb9_0433 : Cover := .fork 14 0 bb9_0434 bb9_0435
theorem cbb9_0433 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 6 1) bb9_0433=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0434,cbb9_0435⟩
def bb9_0455 : Cover := .fork 1 6 bb9_0456 bb9_0459
theorem cbb9_0455 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 2) 0 10) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 3 5) bb9_0455=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0456,cbb9_0459⟩
def bb9_0449 : Cover := .fork 0 10 bb9_0450 bb9_0455
theorem cbb9_0449 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 3 5) bb9_0449=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0450,cbb9_0455⟩
def bb9_0445 : Cover := .fork 0 9 bb9_0446 bb9_0449
theorem cbb9_0445 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 3 5) bb9_0445=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0446,cbb9_0449⟩
def bb9_0444 : Cover := .fork 3 5 bb9_0445 bb9_0462
theorem cbb9_0444 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) bb9_0444=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0445,cbb9_0462⟩
def bb9_0432 : Cover := .fork 6 1 bb9_0433 bb9_0444
theorem cbb9_0432 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) bb9_0432=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0433,cbb9_0444⟩
def bb9_0468 : Cover := .fork 0 7 bb9_0469 bb9_0470
theorem cbb9_0468 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 1 6) 5 4) bb9_0468=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0469,cbb9_0470⟩
def bb9_0475 : Cover := .fork 3 5 bb9_0476 bb9_0481
theorem cbb9_0475 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 5 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 1 6) bb9_0475=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0476,cbb9_0481⟩
def bb9_0467 : Cover := .fork 5 4 bb9_0468 bb9_0475
theorem cbb9_0467 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 1 6) bb9_0467=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0468,cbb9_0475⟩
def bb9_0484 : Cover := .fork 2 6 bb9_0485 bb9_0488
theorem cbb9_0484 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 6 3) 0 7) bb9_0484=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0485,cbb9_0488⟩
def bb9_0483 : Cover := .fork 0 7 bb9_0484 bb9_0491
theorem cbb9_0483 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 6 3) bb9_0483=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0484,cbb9_0491⟩
def bb9_0482 : Cover := .fork 6 3 bb9_0483 bb9_0496
theorem cbb9_0482 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) bb9_0482=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0483,cbb9_0496⟩
def bb9_0466 : Cover := .fork 1 6 bb9_0467 bb9_0482
theorem cbb9_0466 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) bb9_0466=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0467,cbb9_0482⟩
def bb9_0503 : Cover := .fork 6 3 bb9_0504 bb9_0505
theorem cbb9_0503 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 2 5) 4 4) bb9_0503=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0504,cbb9_0505⟩
def bb9_0502 : Cover := .fork 4 4 bb9_0503 bb9_0510
theorem cbb9_0502 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 2 5) bb9_0502=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0503,cbb9_0510⟩
def bb9_0515 : Cover := .fork 0 9 bb9_0516 bb9_0521
theorem cbb9_0515 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 0 9) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) bb9_0515=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0516,cbb9_0521⟩
def bb9_0501 : Cover := .fork 2 5 bb9_0502 bb9_0515
theorem cbb9_0501 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) bb9_0501=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0502,cbb9_0515⟩
def bb9_0465 : Cover := .fork 0 8 bb9_0466 bb9_0501
theorem cbb9_0465 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) bb9_0465=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0466,cbb9_0501⟩
def bb9_0431 : Cover := .fork 6 2 bb9_0432 bb9_0465
theorem cbb9_0431 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) bb9_0431=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0432,cbb9_0465⟩
def bb9_0427 : Cover := .fork 5 3 bb9_0428 bb9_0431
theorem cbb9_0427 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) bb9_0427=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0428,cbb9_0431⟩
def bb9_0542 : Cover := .fork 6 2 bb9_0543 bb9_0546
theorem cbb9_0542 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) 1 7) 6 2) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) 4 3) bb9_0542=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0543,cbb9_0546⟩
def bb9_0536 : Cover := .fork 5 2 bb9_0537 bb9_0542
theorem cbb9_0536 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) 1 7) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) 4 3) bb9_0536=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0537,cbb9_0542⟩
def bb9_0532 : Cover := .fork 6 1 bb9_0533 bb9_0536
theorem cbb9_0532 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) 4 3) bb9_0532=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0533,cbb9_0536⟩
def bb9_0531 : Cover := .fork 4 3 bb9_0532 bb9_0549
theorem cbb9_0531 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) bb9_0531=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0532,cbb9_0549⟩
def bb9_0527 : Cover := .fork 1 6 bb9_0528 bb9_0531
theorem cbb9_0527 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) bb9_0527=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0528,cbb9_0531⟩

end
end KiwiLean.S0047.BaseCert
