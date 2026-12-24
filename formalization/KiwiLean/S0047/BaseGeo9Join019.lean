import KiwiLean.S0047.BaseGeo9Join018
import KiwiLean.S0047.BaseGeo9Part023
import KiwiLean.S0047.BaseGeo9Part024
import KiwiLean.S0047.BaseGeo9Part025
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3352 : Cover := .fork 2 4 bb9_3353 bb9_3366
theorem cbb9_3352 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) bb9_3352=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3353,cbb9_3366⟩
def bb9_3377 : Cover := .fork 2 5 bb9_3378 bb9_3383
theorem cbb9_3377 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 0 6) 10 1) bb9_3377=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3378,cbb9_3383⟩
def bb9_3376 : Cover := .fork 10 1 bb9_3377 bb9_3386
theorem cbb9_3376 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 0 6) bb9_3376=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3377,cbb9_3386⟩
def bb9_3395 : Cover := .fork 7 2 bb9_3396 bb9_3399
theorem cbb9_3395 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) 0 7) 4 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) bb9_3395=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3396,cbb9_3399⟩
def bb9_3391 : Cover := .fork 4 4 bb9_3392 bb9_3395
theorem cbb9_3391 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) bb9_3391=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3392,cbb9_3395⟩
def bb9_3375 : Cover := .fork 0 6 bb9_3376 bb9_3391
theorem cbb9_3375 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) bb9_3375=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3376,cbb9_3391⟩
def bb9_3351 : Cover := .fork 3 4 bb9_3352 bb9_3375
theorem cbb9_3351 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) bb9_3351=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3352,cbb9_3375⟩
def bb9_3413 : Cover := .fork 1 4 bb9_3414 bb9_3419
theorem cbb9_3413 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) 8 3) 10 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) 0 10) 0 9) bb9_3413=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3414,cbb9_3419⟩
def bb9_3411 : Cover := .fork 10 2 bb9_3412 bb9_3413
theorem cbb9_3411 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) 0 10) 0 9) bb9_3411=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3412,cbb9_3413⟩
def bb9_3410 : Cover := .fork 0 9 bb9_3411 bb9_3420
theorem cbb9_3410 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) 8 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) 0 10) bb9_3410=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3411,cbb9_3420⟩
def bb9_3409 : Cover := .fork 0 10 bb9_3410 bb9_3421
theorem cbb9_3409 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) 8 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) bb9_3409=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3410,cbb9_3421⟩
def bb9_3407 : Cover := .fork 8 2 bb9_3408 bb9_3409
theorem cbb9_3407 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) bb9_3407=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3408,cbb9_3409⟩
def bb9_3405 : Cover := .fork 10 1 bb9_3406 bb9_3407
theorem cbb9_3405 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) bb9_3405=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3406,cbb9_3407⟩
def bb9_3425 : Cover := .fork 8 2 bb9_3426 bb9_3427
theorem cbb9_3425 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 2 4) 0 10) 0 9) bb9_3425=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3426,cbb9_3427⟩
def bb9_3424 : Cover := .fork 0 9 bb9_3425 bb9_3432
theorem cbb9_3424 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 2 4) 0 10) bb9_3424=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3425,cbb9_3432⟩
def bb9_3423 : Cover := .fork 0 10 bb9_3424 bb9_3435
theorem cbb9_3423 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 2 4) bb9_3423=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3424,cbb9_3435⟩
def bb9_3442 : Cover := .fork 0 10 bb9_3443 bb9_3448
theorem cbb9_3442 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 1 5) 7 2) bb9_3442=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3443,cbb9_3448⟩
def bb9_3441 : Cover := .fork 7 2 bb9_3442 bb9_3449
theorem cbb9_3441 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 1 5) bb9_3441=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3442,cbb9_3449⟩
def bb9_3440 : Cover := .fork 1 5 bb9_3441 bb9_3452
theorem cbb9_3440 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) 2 5) (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) bb9_3440=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3441,cbb9_3452⟩
def bb9_3422 : Cover := .fork 2 4 bb9_3423 bb9_3440
theorem cbb9_3422 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) bb9_3422=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3423,cbb9_3440⟩
def bb9_3404 : Cover := .fork 4 3 bb9_3405 bb9_3422
theorem cbb9_3404 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) bb9_3404=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3405,cbb9_3422⟩
def bb9_3350 : Cover := .fork 0 8 bb9_3351 bb9_3404
theorem cbb9_3350 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) bb9_3350=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3351,cbb9_3404⟩
def bb9_3244 : Cover := .fork 12 0 bb9_3245 bb9_3350
theorem cbb9_3244 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) bb9_3244=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3245,cbb9_3350⟩
def bb9_3108 : Cover := .fork 11 0 bb9_3109 bb9_3244
theorem cbb9_3108 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 6 3) (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) bb9_3108=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3109,cbb9_3244⟩
def bb9_3466 : Cover := .fork 0 5 bb9_3467 bb9_3472
theorem cbb9_3466 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) 4 5) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 0 6) bb9_3466=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3467,cbb9_3472⟩
def bb9_3464 : Cover := .fork 8 1 bb9_3465 bb9_3466
theorem cbb9_3464 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 0 6) bb9_3464=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3465,cbb9_3466⟩
def bb9_3462 : Cover := .fork 4 4 bb9_3463 bb9_3464
theorem cbb9_3462 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 0 6) bb9_3462=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3463,cbb9_3464⟩
def bb9_3476 : Cover := .fork 0 7 bb9_3477 bb9_3482
theorem cbb9_3476 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 1 5) bb9_3476=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3477,cbb9_3482⟩
def bb9_3475 : Cover := .fork 1 5 bb9_3476 bb9_3485
theorem cbb9_3475 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) bb9_3475=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3476,cbb9_3485⟩
def bb9_3461 : Cover := .fork 0 6 bb9_3462 bb9_3475
theorem cbb9_3461 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) bb9_3461=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3462,cbb9_3475⟩
def bb9_3457 : Cover := .fork 6 3 bb9_3458 bb9_3461
theorem cbb9_3457 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) bb9_3457=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3458,cbb9_3461⟩
def bb9_3487 : Cover := .fork 7 2 bb9_3488 bb9_3491
theorem cbb9_3487 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 8 2) bb9_3487=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3488,cbb9_3491⟩
def bb9_3495 : Cover := .fork 9 2 bb9_3496 bb9_3499
theorem cbb9_3495 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 9 2) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 0 6) bb9_3495=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3496,cbb9_3499⟩
def bb9_3494 : Cover := .fork 0 6 bb9_3495 bb9_3504
theorem cbb9_3494 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 9 2) 8 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) bb9_3494=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3495,cbb9_3504⟩
def bb9_3486 : Cover := .fork 8 2 bb9_3487 bb9_3494
theorem cbb9_3486 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) bb9_3486=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3487,cbb9_3494⟩
def bb9_3456 : Cover := .fork 9 1 bb9_3457 bb9_3486
theorem cbb9_3456 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) bb9_3456=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3457,cbb9_3486⟩
def bb9_3508 : Cover := .fork 9 1 bb9_3509 bb9_3512
theorem cbb9_3508 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) 1 5) 0 9) bb9_3508=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3509,cbb9_3512⟩
def bb9_3518 : Cover := .fork 9 1 bb9_3519 bb9_3520
theorem cbb9_3518 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) 1 5) 2 4) bb9_3518=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3519,cbb9_3520⟩
def bb9_3517 : Cover := .fork 2 4 bb9_3518 bb9_3525
theorem cbb9_3517 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) 1 5) bb9_3517=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3518,cbb9_3525⟩
def bb9_3507 : Cover := .fork 0 9 bb9_3508 bb9_3517
theorem cbb9_3507 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) 1 5) bb9_3507=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3508,cbb9_3517⟩
def bb9_3506 : Cover := .fork 1 5 bb9_3507 bb9_3526
theorem cbb9_3506 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) bb9_3506=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3507,cbb9_3526⟩
def bb9_3505 : Cover := .fork 0 10 bb9_3506 bb9_3529
theorem cbb9_3505 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) bb9_3505=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3506,cbb9_3529⟩
def bb9_3455 : Cover := .fork 0 8 bb9_3456 bb9_3505
theorem cbb9_3455 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) bb9_3455=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3456,cbb9_3505⟩
def bb9_3543 : Cover := .fork 1 4 bb9_3544 bb9_3549
theorem cbb9_3543 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 4 4) 0 7) 5 4) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) bb9_3543=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3544,cbb9_3549⟩
def bb9_3541 : Cover := .fork 8 1 bb9_3542 bb9_3543
theorem cbb9_3541 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 4 4) 0 7) 5 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) bb9_3541=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3542,cbb9_3543⟩

end
end KiwiLean.S0047.BaseCert
