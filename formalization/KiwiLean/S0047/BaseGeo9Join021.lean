import KiwiLean.S0047.BaseGeo9Join017
import KiwiLean.S0047.BaseGeo9Join019
import KiwiLean.S0047.BaseGeo9Join020
import KiwiLean.S0047.BaseGeo9Part026
import KiwiLean.S0047.BaseGeo9Part027
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3696 : Cover := .fork 0 10 bb9_3697 bb9_3706
theorem cbb9_3696 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) 1 3) 17 0) bb9_3696=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3697,cbb9_3706⟩
def bb9_3695 : Cover := .fork 17 0 bb9_3696 bb9_3707
theorem cbb9_3695 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) 1 3) bb9_3695=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3696,cbb9_3707⟩
def bb9_3712 : Cover := .fork 0 9 bb9_3713 bb9_3718
theorem cbb9_3712 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) bb9_3712=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3713,cbb9_3718⟩
def bb9_3694 : Cover := .fork 1 3 bb9_3695 bb9_3712
theorem cbb9_3694 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) bb9_3694=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3695,cbb9_3712⟩
def bb9_3692 : Cover := .fork 0 8 bb9_3693 bb9_3694
theorem cbb9_3692 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) bb9_3692=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3693,cbb9_3694⟩
def bb9_3719 : Cover := .fork 2 3 bb9_3720 bb9_3725
theorem cbb9_3719 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) bb9_3719=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3720,cbb9_3725⟩
def bb9_3691 : Cover := .fork 1 4 bb9_3692 bb9_3719
theorem cbb9_3691 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) bb9_3691=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3692,cbb9_3719⟩
def bb9_3689 : Cover := .fork 0 6 bb9_3690 bb9_3691
theorem cbb9_3689 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) bb9_3689=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3690,cbb9_3691⟩
def bb9_3737 : Cover := .fork 1 3 bb9_3738 bb9_3743
theorem cbb9_3737 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 0 7) 0 8) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 7 2) bb9_3737=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3738,cbb9_3743⟩
def bb9_3735 : Cover := .fork 0 8 bb9_3736 bb9_3737
theorem cbb9_3735 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 0 7) 0 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 7 2) bb9_3735=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3736,cbb9_3737⟩
def bb9_3733 : Cover := .fork 0 7 bb9_3734 bb9_3735
theorem cbb9_3733 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 7 2) bb9_3733=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3734,cbb9_3735⟩
def bb9_3731 : Cover := .fork 0 6 bb9_3732 bb9_3733
theorem cbb9_3731 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 7 2) bb9_3731=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3732,cbb9_3733⟩
def bb9_3749 : Cover := .fork 0 8 bb9_3750 bb9_3751
theorem cbb9_3749 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 7 3) 0 7) 0 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 1 3) bb9_3749=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3750,cbb9_3751⟩
def bb9_3747 : Cover := .fork 0 7 bb9_3748 bb9_3749
theorem cbb9_3747 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 7 3) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 1 3) bb9_3747=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3748,cbb9_3749⟩
def bb9_3746 : Cover := .fork 1 3 bb9_3747 bb9_3756
theorem cbb9_3746 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 7 3) 0 7) (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) bb9_3746=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3747,cbb9_3756⟩
def bb9_3744 : Cover := .fork 0 6 bb9_3745 bb9_3746
theorem cbb9_3744 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 7 3) (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) bb9_3744=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3745,cbb9_3746⟩
def bb9_3730 : Cover := .fork 7 2 bb9_3731 bb9_3744
theorem cbb9_3730 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) bb9_3730=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3731,cbb9_3744⟩
def bb9_3728 : Cover := .fork 0 5 bb9_3729 bb9_3730
theorem cbb9_3728 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) bb9_3728=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3729,cbb9_3730⟩
def bb9_3688 : Cover := .fork 18 0 bb9_3689 bb9_3728
theorem cbb9_3688 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) bb9_3688=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3689,cbb9_3728⟩
def bb9_3616 : Cover := .fork 16 0 bb9_3617 bb9_3688
theorem cbb9_3616 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) bb9_3616=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3617,cbb9_3688⟩
def bb9_3767 : Cover := .fork 2 4 bb9_3768 bb9_3771
theorem cbb9_3767 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) 11 1) bb9_3767=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3768,cbb9_3771⟩
def bb9_3775 : Cover := .fork 12 1 bb9_3776 bb9_3781
theorem cbb9_3775 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) 11 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) 4 3) bb9_3775=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3776,cbb9_3781⟩
def bb9_3788 : Cover := .fork 1 4 bb9_3789 bb9_3794
theorem cbb9_3788 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) 11 2) 4 4) 7 3) (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) bb9_3788=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3789,cbb9_3794⟩
def bb9_3784 : Cover := .fork 7 2 bb9_3785 bb9_3788
theorem cbb9_3784 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) 11 2) 4 4) (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) bb9_3784=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3785,cbb9_3788⟩
def bb9_3774 : Cover := .fork 4 3 bb9_3775 bb9_3784
theorem cbb9_3774 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) 11 2) (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) bb9_3774=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3775,cbb9_3784⟩
def bb9_3766 : Cover := .fork 11 1 bb9_3767 bb9_3774
theorem cbb9_3766 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) bb9_3766=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3767,cbb9_3774⟩
def bb9_3762 : Cover := .fork 0 6 bb9_3763 bb9_3766
theorem cbb9_3762 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) bb9_3762=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3763,cbb9_3766⟩
def bb9_3805 : Cover := .fork 8 2 bb9_3806 bb9_3809
theorem cbb9_3805 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 0 6) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) 4 3) bb9_3805=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3806,cbb9_3809⟩
def bb9_3801 : Cover := .fork 7 2 bb9_3802 bb9_3805
theorem cbb9_3801 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 0 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) 4 3) bb9_3801=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3802,cbb9_3805⟩
def bb9_3814 : Cover := .fork 0 6 bb9_3815 bb9_3816
theorem cbb9_3814 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 0 6) 4 4) (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) bb9_3814=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3815,cbb9_3816⟩
def bb9_3800 : Cover := .fork 4 3 bb9_3801 bb9_3814
theorem cbb9_3800 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 0 6) (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) bb9_3800=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3801,cbb9_3814⟩
def bb9_3798 : Cover := .fork 0 5 bb9_3799 bb9_3800
theorem cbb9_3798 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) bb9_3798=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3799,cbb9_3800⟩
def bb9_3823 : Cover := .fork 7 2 bb9_3824 bb9_3827
theorem cbb9_3823 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 4 3) 2 4) bb9_3823=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3824,cbb9_3827⟩
def bb9_3822 : Cover := .fork 2 4 bb9_3823 bb9_3832
theorem cbb9_3822 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) (upperCut (upperCut (fun _=>tri 9) 1 6) 4 3) bb9_3822=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3823,cbb9_3832⟩
def bb9_3839 : Cover := .fork 2 4 bb9_3840 bb9_3845
theorem cbb9_3839 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) 4 4) 0 6) (upperCut (fun _=>tri 9) 1 6) bb9_3839=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3840,cbb9_3845⟩
def bb9_3837 : Cover := .fork 0 5 bb9_3838 bb9_3839
theorem cbb9_3837 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) 4 4) (upperCut (fun _=>tri 9) 1 6) bb9_3837=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3838,cbb9_3839⟩
def bb9_3821 : Cover := .fork 4 3 bb9_3822 bb9_3837
theorem cbb9_3821 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) (upperCut (fun _=>tri 9) 1 6) bb9_3821=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3822,cbb9_3837⟩
def bb9_3797 : Cover := .fork 1 4 bb9_3798 bb9_3821
theorem cbb9_3797 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) (upperCut (fun _=>tri 9) 1 6) bb9_3797=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3798,cbb9_3821⟩
def bb9_3761 : Cover := .fork 15 0 bb9_3762 bb9_3797
theorem cbb9_3761 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) (upperCut (fun _=>tri 9) 1 6) bb9_3761=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3762,cbb9_3797⟩
def bb9_3615 : Cover := .fork 3 3 bb9_3616 bb9_3761
theorem cbb9_3615 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) (upperCut (fun _=>tri 9) 1 6) bb9_3615=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3616,cbb9_3761⟩
def bb9_3453 : Cover := .fork 10 1 bb9_3454 bb9_3615
theorem cbb9_3453 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) (upperCut (fun _=>tri 9) 1 6) bb9_3453=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3454,cbb9_3615⟩
def bb9_3107 : Cover := .fork 13 0 bb9_3108 bb9_3453
theorem cbb9_3107 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 6 3) (upperCut (fun _=>tri 9) 1 6) bb9_3107=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3108,cbb9_3453⟩
def bb9_2317 : Cover := .fork 6 2 bb9_2318 bb9_3107
theorem cbb9_2317 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 7 2) (upperCut (fun _=>tri 9) 1 6) bb9_2317=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2318,cbb9_3107⟩
def bb9_3863 : Cover := .fork 0 8 bb9_3864 bb9_3867
theorem cbb9_3863 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 14 1) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 2 6) bb9_3863=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3864,cbb9_3867⟩
def bb9_3859 : Cover := .fork 3 3 bb9_3860 bb9_3863
theorem cbb9_3859 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 2 6) bb9_3859=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3860,cbb9_3863⟩

end
end KiwiLean.S0047.BaseCert
