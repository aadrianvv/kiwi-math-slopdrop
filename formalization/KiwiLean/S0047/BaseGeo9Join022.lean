import KiwiLean.S0047.BaseGeo9Join021
import KiwiLean.S0047.BaseGeo9Part027
import KiwiLean.S0047.BaseGeo9Part028
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3853 : Cover := .fork 14 0 bb9_3854 bb9_3859
theorem cbb9_3853 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 2 6) bb9_3853=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3854,cbb9_3859⟩
def bb9_3875 : Cover := .fork 0 8 bb9_3876 bb9_3879
theorem cbb9_3875 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 2 7) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 1 8) bb9_3875=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3876,cbb9_3879⟩
def bb9_3874 : Cover := .fork 1 8 bb9_3875 bb9_3882
theorem cbb9_3874 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 2 7) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) bb9_3874=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3875,cbb9_3882⟩
def bb9_3870 : Cover := .fork 2 7 bb9_3871 bb9_3874
theorem cbb9_3870 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) bb9_3870=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3871,cbb9_3874⟩
def bb9_3852 : Cover := .fork 2 6 bb9_3853 bb9_3870
theorem cbb9_3852 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) bb9_3852=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3853,cbb9_3870⟩
def bb9_3896 : Cover := .fork 0 8 bb9_3897 bb9_3900
theorem cbb9_3896 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 3 4) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 4 3) bb9_3896=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3897,cbb9_3900⟩
def bb9_3892 : Cover := .fork 2 6 bb9_3893 bb9_3896
theorem cbb9_3892 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 4 3) bb9_3892=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3893,cbb9_3896⟩
def bb9_3888 : Cover := .fork 3 3 bb9_3889 bb9_3892
theorem cbb9_3888 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 4 3) bb9_3888=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3889,cbb9_3892⟩
def bb9_3904 : Cover := .fork 10 1 bb9_3905 bb9_3910
theorem cbb9_3904 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 3) bb9_3904=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3905,cbb9_3910⟩
def bb9_3915 : Cover := .fork 9 1 bb9_3916 bb9_3921
theorem cbb9_3915 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 4 4) 5 4) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) bb9_3915=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3916,cbb9_3921⟩
def bb9_3911 : Cover := .fork 0 8 bb9_3912 bb9_3915
theorem cbb9_3911 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) bb9_3911=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3912,cbb9_3915⟩
def bb9_3903 : Cover := .fork 5 3 bb9_3904 bb9_3911
theorem cbb9_3903 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) bb9_3903=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3904,cbb9_3911⟩
def bb9_3887 : Cover := .fork 4 3 bb9_3888 bb9_3903
theorem cbb9_3887 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) bb9_3887=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3888,cbb9_3903⟩
def bb9_3851 : Cover := .fork 5 2 bb9_3852 bb9_3887
theorem cbb9_3851 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) bb9_3851=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3852,cbb9_3887⟩
def bb9_3936 : Cover := .fork 2 6 bb9_3937 bb9_3942
theorem cbb9_3936 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) 4 3) bb9_3936=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3937,cbb9_3942⟩
def bb9_3932 : Cover := .fork 3 3 bb9_3933 bb9_3936
theorem cbb9_3932 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) 4 3) bb9_3932=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3933,cbb9_3936⟩
def bb9_3949 : Cover := .fork 1 8 bb9_3950 bb9_3951
theorem cbb9_3949 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) bb9_3949=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3950,cbb9_3951⟩
def bb9_3943 : Cover := .fork 5 3 bb9_3944 bb9_3949
theorem cbb9_3943 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) bb9_3943=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3944,cbb9_3949⟩
def bb9_3931 : Cover := .fork 4 3 bb9_3932 bb9_3943
theorem cbb9_3931 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) bb9_3931=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3932,cbb9_3943⟩
def bb9_3927 : Cover := .fork 5 2 bb9_3928 bb9_3931
theorem cbb9_3927 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) bb9_3927=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3928,cbb9_3931⟩
def bb9_3965 : Cover := .fork 1 7 bb9_3966 bb9_3969
theorem cbb9_3965 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 1 8) 2 5) bb9_3965=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3966,cbb9_3969⟩
def bb9_3959 : Cover := .fork 2 4 bb9_3960 bb9_3965
theorem cbb9_3959 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 1 8) 2 5) bb9_3959=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3960,cbb9_3965⟩
def bb9_3958 : Cover := .fork 2 5 bb9_3959 bb9_3972
theorem cbb9_3958 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 1 8) bb9_3958=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3959,cbb9_3972⟩
def bb9_3978 : Cover := .fork 1 9 bb9_3979 bb9_3982
theorem cbb9_3978 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 4 2) bb9_3978=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3979,cbb9_3982⟩
def bb9_3985 : Cover := .fork 3 3 bb9_3986 bb9_3991
theorem cbb9_3985 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 1 9) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) bb9_3985=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3986,cbb9_3991⟩
def bb9_3977 : Cover := .fork 4 2 bb9_3978 bb9_3985
theorem cbb9_3977 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) bb9_3977=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3978,cbb9_3985⟩
def bb9_3957 : Cover := .fork 1 8 bb9_3958 bb9_3977
theorem cbb9_3957 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) bb9_3957=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3958,cbb9_3977⟩
def bb9_3999 : Cover := .fork 1 9 bb9_4000 bb9_4005
theorem cbb9_3999 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 4 2) bb9_3999=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4000,cbb9_4005⟩
def bb9_3993 : Cover := .fork 1 8 bb9_3994 bb9_3999
theorem cbb9_3993 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 4 2) bb9_3993=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3994,cbb9_3999⟩
def bb9_4011 : Cover := .fork 5 2 bb9_4012 bb9_4015
theorem cbb9_4011 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 3 3) bb9_4011=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4012,cbb9_4015⟩
def bb9_4010 : Cover := .fork 3 3 bb9_4011 bb9_4018
theorem cbb9_4010 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) bb9_4010=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4011,cbb9_4018⟩
def bb9_3992 : Cover := .fork 4 2 bb9_3993 bb9_4010
theorem cbb9_3992 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) bb9_3992=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3993,cbb9_4010⟩
def bb9_3956 : Cover := .fork 14 0 bb9_3957 bb9_3992
theorem cbb9_3956 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) bb9_3956=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3957,cbb9_3992⟩
def bb9_3926 : Cover := .fork 13 0 bb9_3927 bb9_3956
theorem cbb9_3926 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) bb9_3926=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3927,cbb9_3956⟩
def bb9_3850 : Cover := .fork 0 9 bb9_3851 bb9_3926
theorem cbb9_3850 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) bb9_3850=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3851,cbb9_3926⟩
def bb9_4026 : Cover := .fork 2 3 bb9_4027 bb9_4030
theorem cbb9_4026 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 11 1) 0 9) bb9_4026=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4027,cbb9_4030⟩
def bb9_4033 : Cover := .fork 2 3 bb9_4034 bb9_4037
theorem cbb9_4033 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 11 1) bb9_4033=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4034,cbb9_4037⟩
def bb9_4025 : Cover := .fork 0 9 bb9_4026 bb9_4033
theorem cbb9_4025 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 11 1) bb9_4025=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4026,cbb9_4033⟩
def bb9_4023 : Cover := .fork 0 8 bb9_4024 bb9_4025
theorem cbb9_4023 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 11 1) bb9_4023=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4024,cbb9_4025⟩
def bb9_4041 : Cover := .fork 0 8 bb9_4042 bb9_4043
theorem cbb9_4041 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 13 1) bb9_4041=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4042,cbb9_4043⟩
def bb9_4040 : Cover := .fork 13 1 bb9_4041 bb9_4048
theorem cbb9_4040 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) bb9_4040=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4041,cbb9_4048⟩
def bb9_4022 : Cover := .fork 11 1 bb9_4023 bb9_4040
theorem cbb9_4022 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) bb9_4022=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4023,cbb9_4040⟩
def bb9_4057 : Cover := .fork 0 9 bb9_4058 bb9_4061
theorem cbb9_4057 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 5 2) 10 1) bb9_4057=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4058,cbb9_4061⟩
def bb9_4055 : Cover := .fork 0 8 bb9_4056 bb9_4057
theorem cbb9_4055 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 5 2) 10 1) bb9_4055=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4056,cbb9_4057⟩
def bb9_4064 : Cover := .fork 12 1 bb9_4065 bb9_4070
theorem cbb9_4064 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 5 2) bb9_4064=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4065,cbb9_4070⟩

end
end KiwiLean.S0047.BaseCert
