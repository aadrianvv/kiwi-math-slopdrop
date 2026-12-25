import KiwiLean.S0047.BaseGeo8Join000
import KiwiLean.S0047.BaseGeo8Join001
import KiwiLean.S0047.BaseGeo8Part002
import KiwiLean.S0047.BaseGeo8Part003
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0327 : Cover := .fork 0 7 bb8_0328 bb8_0359
theorem cbb8_0327 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) (upperCut (fun _=>tri 8) 10 0) bb8_0327=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0328,cbb8_0359⟩
def bb8_0321 : Cover := .fork 5 3 bb8_0322 bb8_0327
theorem cbb8_0321 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) (upperCut (fun _=>tri 8) 10 0) bb8_0321=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0322,cbb8_0327⟩
def bb8_0313 : Cover := .fork 4 3 bb8_0314 bb8_0321
theorem cbb8_0313 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 5 3) (upperCut (fun _=>tri 8) 10 0) bb8_0313=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0314,cbb8_0321⟩
def bb8_0187 : Cover := .fork 5 2 bb8_0188 bb8_0313
theorem cbb8_0187 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 4 3) (upperCut (fun _=>tri 8) 10 0) bb8_0187=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0188,cbb8_0313⟩
def bb8_0001 : Cover := .fork 4 2 bb8_0002 bb8_0187
theorem cbb8_0001 : checkTree 8 (fun _=>true) (fun _=>true) startLo (upperCut (fun _=>tri 8) 10 0) bb8_0001=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0002,cbb8_0187⟩
def bb8_0391 : Cover := .fork 0 4 bb8_0392 bb8_0397
theorem cbb8_0391 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 6 3) 7 3) 3 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) bb8_0391=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0392,cbb8_0397⟩
def bb8_0389 : Cover := .fork 5 3 bb8_0390 bb8_0391
theorem cbb8_0389 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 6 3) 7 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) bb8_0389=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0390,cbb8_0391⟩
def bb8_0387 : Cover := .fork 3 3 bb8_0388 bb8_0389
theorem cbb8_0387 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 6 3) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) bb8_0387=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0388,cbb8_0389⟩
def bb8_0383 : Cover := .fork 7 2 bb8_0384 bb8_0387
theorem cbb8_0383 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) bb8_0383=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0384,cbb8_0387⟩
def bb8_0381 : Cover := .fork 6 2 bb8_0382 bb8_0383
theorem cbb8_0381 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) bb8_0381=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0382,cbb8_0383⟩
def bb8_0380 : Cover := .fork 20 0 bb8_0381 bb8_0400
theorem cbb8_0380 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) bb8_0380=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0381,cbb8_0400⟩
def bb8_0402 : Cover := .fork 13 0 bb8_0403 bb8_0408
theorem cbb8_0402 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 15 0) bb8_0402=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0403,cbb8_0408⟩
def bb8_0401 : Cover := .fork 15 0 bb8_0402 bb8_0411
theorem cbb8_0401 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 9 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) bb8_0401=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0402,cbb8_0411⟩
def bb8_0379 : Cover := .fork 9 1 bb8_0380 bb8_0401
theorem cbb8_0379 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) bb8_0379=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0380,cbb8_0401⟩
def bb8_0420 : Cover := .fork 3 2 bb8_0421 bb8_0426
theorem cbb8_0420 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 6 2) 4 2) bb8_0420=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0421,cbb8_0426⟩
def bb8_0418 : Cover := .fork 1 5 bb8_0419 bb8_0420
theorem cbb8_0418 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 6 2) 4 2) bb8_0418=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0419,cbb8_0420⟩
def bb8_0417 : Cover := .fork 4 2 bb8_0418 bb8_0427
theorem cbb8_0417 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 6 2) bb8_0417=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0418,cbb8_0427⟩
def bb8_0435 : Cover := .fork 11 0 bb8_0436 bb8_0441
theorem cbb8_0435 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 6 3) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 12 0) bb8_0435=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0436,cbb8_0441⟩
def bb8_0433 : Cover := .fork 8 2 bb8_0434 bb8_0435
theorem cbb8_0433 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 12 0) bb8_0433=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0434,cbb8_0435⟩
def bb8_0432 : Cover := .fork 12 0 bb8_0433 bb8_0444
theorem cbb8_0432 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) bb8_0432=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0433,cbb8_0444⟩
def bb8_0416 : Cover := .fork 6 2 bb8_0417 bb8_0432
theorem cbb8_0416 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) bb8_0416=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0417,cbb8_0432⟩
def bb8_0450 : Cover := .fork 13 0 bb8_0451 bb8_0456
theorem cbb8_0450 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 10 1) bb8_0450=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0451,cbb8_0456⟩
def bb8_0457 : Cover := .fork 11 1 bb8_0458 bb8_0463
theorem cbb8_0457 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 4) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) bb8_0457=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0458,cbb8_0463⟩
def bb8_0449 : Cover := .fork 10 1 bb8_0450 bb8_0457
theorem cbb8_0449 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) bb8_0449=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0450,cbb8_0457⟩
def bb8_0415 : Cover := .fork 2 3 bb8_0416 bb8_0449
theorem cbb8_0415 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) bb8_0415=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0416,cbb8_0449⟩
def bb8_0471 : Cover := .fork 12 0 bb8_0472 bb8_0475
theorem cbb8_0471 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 6 2) bb8_0471=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0472,cbb8_0475⟩
def bb8_0469 : Cover := .fork 9 1 bb8_0470 bb8_0471
theorem cbb8_0469 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 6 2) bb8_0469=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0470,cbb8_0471⟩
def bb8_0490 : Cover := .fork 0 5 bb8_0491 bb8_0496
theorem cbb8_0490 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) 6 3) 8 2) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) bb8_0490=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0491,cbb8_0496⟩
def bb8_0484 : Cover := .fork 4 3 bb8_0485 bb8_0490
theorem cbb8_0484 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) 6 3) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) bb8_0484=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0485,cbb8_0490⟩
def bb8_0480 : Cover := .fork 8 1 bb8_0481 bb8_0484
theorem cbb8_0480 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) 6 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) bb8_0480=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0481,cbb8_0484⟩
def bb8_0468 : Cover := .fork 6 2 bb8_0469 bb8_0480
theorem cbb8_0468 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) bb8_0468=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0469,cbb8_0480⟩
def bb8_0414 : Cover := .fork 3 3 bb8_0415 bb8_0468
theorem cbb8_0414 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) bb8_0414=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0415,cbb8_0468⟩
def bb8_0413 : Cover := .fork 15 0 bb8_0414 bb8_0497
theorem cbb8_0413 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) bb8_0413=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0414,cbb8_0497⟩
def bb8_0505 : Cover := .fork 0 5 bb8_0506 bb8_0511
theorem cbb8_0505 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) 8 1) 1 5) bb8_0505=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0506,cbb8_0511⟩
def bb8_0504 : Cover := .fork 1 5 bb8_0505 bb8_0514
theorem cbb8_0504 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) 8 1) bb8_0504=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0505,cbb8_0514⟩
def bb8_0518 : Cover := .fork 9 1 bb8_0519 bb8_0522
theorem cbb8_0518 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 8 2) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) 0 5) bb8_0518=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0519,cbb8_0522⟩
def bb8_0527 : Cover := .fork 3 3 bb8_0528 bb8_0533
theorem cbb8_0527 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 8 2) 5 3) 0 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) bb8_0527=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0528,cbb8_0533⟩
def bb8_0517 : Cover := .fork 0 5 bb8_0518 bb8_0527
theorem cbb8_0517 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 8 2) 5 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) bb8_0517=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0518,cbb8_0527⟩
def bb8_0515 : Cover := .fork 5 2 bb8_0516 bb8_0517
theorem cbb8_0515 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) bb8_0515=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0516,cbb8_0517⟩
def bb8_0503 : Cover := .fork 8 1 bb8_0504 bb8_0515
theorem cbb8_0503 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) bb8_0503=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0504,cbb8_0515⟩
def bb8_0542 : Cover := .fork 4 2 bb8_0543 bb8_0546
theorem cbb8_0542 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 7 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 15 0) 3 3) bb8_0542=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0543,cbb8_0546⟩
def bb8_0541 : Cover := .fork 3 3 bb8_0542 bb8_0549
theorem cbb8_0541 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 7 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 15 0) bb8_0541=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0542,cbb8_0549⟩
def bb8_0539 : Cover := .fork 7 1 bb8_0540 bb8_0541
theorem cbb8_0539 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 15 0) bb8_0539=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0540,cbb8_0541⟩
def bb8_0554 : Cover := .fork 1 5 bb8_0555 bb8_0556
theorem cbb8_0554 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 15 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 3 3) 6 1) bb8_0554=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0555,cbb8_0556⟩
def bb8_0553 : Cover := .fork 6 1 bb8_0554 bb8_0561
theorem cbb8_0553 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 3 3) bb8_0553=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0554,cbb8_0561⟩

end
end KiwiLean.S0047.BaseCert
