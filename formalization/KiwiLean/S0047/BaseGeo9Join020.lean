import KiwiLean.S0047.BaseGeo9Join019
import KiwiLean.S0047.BaseGeo9Part025
import KiwiLean.S0047.BaseGeo9Part026
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3539 : Cover := .fork 5 3 bb9_3540 bb9_3541
theorem cbb9_3539 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 4 4) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) bb9_3539=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3540,cbb9_3541⟩
def bb9_3537 : Cover := .fork 0 6 bb9_3538 bb9_3539
theorem cbb9_3537 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) bb9_3537=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3538,cbb9_3539⟩
def bb9_3535 : Cover := .fork 4 3 bb9_3536 bb9_3537
theorem cbb9_3535 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) bb9_3535=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3536,cbb9_3537⟩
def bb9_3558 : Cover := .fork 1 4 bb9_3559 bb9_3564
theorem cbb9_3558 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 0 8) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) 7 2) bb9_3558=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3559,cbb9_3564⟩
def bb9_3554 : Cover := .fork 8 1 bb9_3555 bb9_3558
theorem cbb9_3554 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) 7 2) bb9_3554=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3555,cbb9_3558⟩
def bb9_3552 : Cover := .fork 0 7 bb9_3553 bb9_3554
theorem cbb9_3552 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) 7 2) bb9_3552=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3553,cbb9_3554⟩
def bb9_3567 : Cover := .fork 1 4 bb9_3568 bb9_3573
theorem cbb9_3567 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 7 3) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) bb9_3567=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3568,cbb9_3573⟩
def bb9_3565 : Cover := .fork 0 6 bb9_3566 bb9_3567
theorem cbb9_3565 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) bb9_3565=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3566,cbb9_3567⟩
def bb9_3551 : Cover := .fork 7 2 bb9_3552 bb9_3565
theorem cbb9_3551 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) bb9_3551=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3552,cbb9_3565⟩
def bb9_3578 : Cover := .fork 0 6 bb9_3579 bb9_3580
theorem cbb9_3578 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) 22 0) bb9_3578=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3579,cbb9_3580⟩
def bb9_3589 : Cover := .fork 0 7 bb9_3590 bb9_3591
theorem cbb9_3589 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 22 1) 0 6) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) bb9_3589=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3590,cbb9_3591⟩
def bb9_3587 : Cover := .fork 0 6 bb9_3588 bb9_3589
theorem cbb9_3587 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 22 1) 0 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) bb9_3587=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3588,cbb9_3589⟩
def bb9_3585 : Cover := .fork 0 5 bb9_3586 bb9_3587
theorem cbb9_3585 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 22 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) bb9_3585=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3586,cbb9_3587⟩
def bb9_3577 : Cover := .fork 22 0 bb9_3578 bb9_3585
theorem cbb9_3577 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) bb9_3577=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3578,cbb9_3585⟩
def bb9_3605 : Cover := .fork 0 8 bb9_3606 bb9_3607
theorem cbb9_3605 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) 0 7) 0 8) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 1 3) bb9_3605=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3606,cbb9_3607⟩
def bb9_3604 : Cover := .fork 1 3 bb9_3605 bb9_3612
theorem cbb9_3604 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) 0 7) 0 8) 8 2) (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) bb9_3604=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3605,cbb9_3612⟩
def bb9_3602 : Cover := .fork 8 1 bb9_3603 bb9_3604
theorem cbb9_3602 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) 0 7) 0 8) (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) bb9_3602=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3603,cbb9_3604⟩
def bb9_3600 : Cover := .fork 0 7 bb9_3601 bb9_3602
theorem cbb9_3600 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) 0 7) (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) bb9_3600=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3601,cbb9_3602⟩
def bb9_3598 : Cover := .fork 0 6 bb9_3599 bb9_3600
theorem cbb9_3598 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) bb9_3598=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3599,cbb9_3600⟩
def bb9_3596 : Cover := .fork 0 5 bb9_3597 bb9_3598
theorem cbb9_3596 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) bb9_3596=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3597,cbb9_3598⟩
def bb9_3576 : Cover := .fork 7 2 bb9_3577 bb9_3596
theorem cbb9_3576 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) bb9_3576=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3577,cbb9_3596⟩
def bb9_3550 : Cover := .fork 20 0 bb9_3551 bb9_3576
theorem cbb9_3550 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) bb9_3550=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3551,cbb9_3576⟩
def bb9_3534 : Cover := .fork 18 0 bb9_3535 bb9_3550
theorem cbb9_3534 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) bb9_3534=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3535,cbb9_3550⟩
def bb9_3454 : Cover := .fork 16 0 bb9_3455 bb9_3534
theorem cbb9_3454 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) bb9_3454=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3455,cbb9_3534⟩
def bb9_3625 : Cover := .fork 1 4 bb9_3626 bb9_3631
theorem cbb9_3625 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 15 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) 0 10) 0 9) bb9_3625=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3626,cbb9_3631⟩
def bb9_3624 : Cover := .fork 0 9 bb9_3625 bb9_3632
theorem cbb9_3624 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 15 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) 0 10) bb9_3624=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3625,cbb9_3632⟩
def bb9_3622 : Cover := .fork 0 8 bb9_3623 bb9_3624
theorem cbb9_3622 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) 0 10) bb9_3622=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3623,cbb9_3624⟩
def bb9_3620 : Cover := .fork 15 0 bb9_3621 bb9_3622
theorem cbb9_3620 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) 0 10) bb9_3620=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3621,cbb9_3622⟩
def bb9_3619 : Cover := .fork 0 10 bb9_3620 bb9_3633
theorem cbb9_3619 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) bb9_3619=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3620,cbb9_3633⟩
def bb9_3654 : Cover := .fork 0 9 bb9_3655 bb9_3660
theorem cbb9_3654 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) 10 3) 14 1) 0 9) 11 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) bb9_3654=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3655,cbb9_3660⟩
def bb9_3652 : Cover := .fork 11 1 bb9_3653 bb9_3654
theorem cbb9_3652 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) 10 3) 14 1) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) bb9_3652=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3653,cbb9_3654⟩
def bb9_3650 : Cover := .fork 0 8 bb9_3651 bb9_3652
theorem cbb9_3650 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) 10 3) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) bb9_3650=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3651,cbb9_3652⟩
def bb9_3644 : Cover := .fork 14 0 bb9_3645 bb9_3650
theorem cbb9_3644 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) 10 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) bb9_3644=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3645,cbb9_3650⟩
def bb9_3638 : Cover := .fork 10 2 bb9_3639 bb9_3644
theorem cbb9_3638 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) bb9_3638=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3639,cbb9_3644⟩
def bb9_3634 : Cover := .fork 0 7 bb9_3635 bb9_3638
theorem cbb9_3634 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) bb9_3634=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3635,cbb9_3638⟩
def bb9_3618 : Cover := .fork 9 2 bb9_3619 bb9_3634
theorem cbb9_3618 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) bb9_3618=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3619,cbb9_3634⟩
def bb9_3664 : Cover := .fork 2 4 bb9_3665 bb9_3668
theorem cbb9_3664 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 11 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 12 1) bb9_3664=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3665,cbb9_3668⟩
def bb9_3662 : Cover := .fork 11 1 bb9_3663 bb9_3664
theorem cbb9_3662 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 12 1) bb9_3662=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3663,cbb9_3664⟩
def bb9_3680 : Cover := .fork 0 5 bb9_3681 bb9_3682
theorem cbb9_3680 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 12 2) 8 3) 13 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 1 4) bb9_3680=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3681,cbb9_3682⟩
def bb9_3679 : Cover := .fork 1 4 bb9_3680 bb9_3687
theorem cbb9_3679 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 12 2) 8 3) 13 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) bb9_3679=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3680,cbb9_3687⟩
def bb9_3673 : Cover := .fork 13 1 bb9_3674 bb9_3679
theorem cbb9_3673 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 12 2) 8 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) bb9_3673=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3674,cbb9_3679⟩
def bb9_3671 : Cover := .fork 8 2 bb9_3672 bb9_3673
theorem cbb9_3671 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 12 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) bb9_3671=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3672,cbb9_3673⟩
def bb9_3661 : Cover := .fork 12 1 bb9_3662 bb9_3671
theorem cbb9_3661 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) bb9_3661=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3662,cbb9_3671⟩
def bb9_3617 : Cover := .fork 2 3 bb9_3618 bb9_3661
theorem cbb9_3617 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) bb9_3617=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3618,cbb9_3661⟩
def bb9_3697 : Cover := .fork 0 9 bb9_3698 bb9_3703
theorem cbb9_3697 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) 1 3) 17 0) 0 10) bb9_3697=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3698,cbb9_3703⟩

end
end KiwiLean.S0047.BaseCert
