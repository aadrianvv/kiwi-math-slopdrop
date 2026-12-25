import KiwiLean.S0047.BaseGeo9Join004
import KiwiLean.S0047.BaseGeo9Part006
import KiwiLean.S0047.BaseGeo9Part007
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0907 : Cover := .fork 0 7 bb9_0908 bb9_0909
theorem cbb9_0907 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 6 2) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 5 3) bb9_0907=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0908,cbb9_0909⟩
def bb9_0914 : Cover := .fork 0 6 bb9_0915 bb9_0916
theorem cbb9_0914 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 6 2) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) bb9_0914=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0915,cbb9_0916⟩
def bb9_0906 : Cover := .fork 5 3 bb9_0907 bb9_0914
theorem cbb9_0906 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 6 2) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) bb9_0906=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0907,cbb9_0914⟩
def bb9_0894 : Cover := .fork 4 3 bb9_0895 bb9_0906
theorem cbb9_0894 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) bb9_0894=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0895,cbb9_0906⟩
def bb9_0862 : Cover := .fork 6 1 bb9_0863 bb9_0894
theorem cbb9_0862 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) bb9_0862=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0863,cbb9_0894⟩
def bb9_0706 : Cover := .fork 4 2 bb9_0707 bb9_0862
theorem cbb9_0706 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 17 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) bb9_0706=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0707,cbb9_0862⟩
def bb9_0930 : Cover := .fork 5 2 bb9_0931 bb9_0934
theorem cbb9_0930 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 0 11) 26 0) bb9_0930=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0931,cbb9_0934⟩
def bb9_0926 : Cover := .fork 6 1 bb9_0927 bb9_0930
theorem cbb9_0926 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 0 11) 26 0) bb9_0926=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0927,cbb9_0930⟩
def bb9_0943 : Cover := .fork 1 3 bb9_0944 bb9_0947
theorem cbb9_0943 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 26 1) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 0 11) 2 2) 4 1) bb9_0943=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0944,cbb9_0947⟩
def bb9_0939 : Cover := .fork 1 2 bb9_0940 bb9_0943
theorem cbb9_0939 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 26 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 0 11) 2 2) 4 1) bb9_0939=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0940,cbb9_0943⟩
def bb9_0950 : Cover := .fork 1 2 bb9_0951 bb9_0954
theorem cbb9_0950 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 26 1) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 0 11) 2 2) bb9_0950=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0951,cbb9_0954⟩
def bb9_0938 : Cover := .fork 4 1 bb9_0939 bb9_0950
theorem cbb9_0938 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 26 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 0 11) 2 2) bb9_0938=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0939,cbb9_0950⟩
def bb9_0959 : Cover := .fork 1 3 bb9_0960 bb9_0965
theorem cbb9_0959 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 26 1) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 0 11) bb9_0959=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0960,cbb9_0965⟩
def bb9_0937 : Cover := .fork 2 2 bb9_0938 bb9_0959
theorem cbb9_0937 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 26 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 0 11) bb9_0937=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0938,cbb9_0959⟩
def bb9_0925 : Cover := .fork 26 0 bb9_0926 bb9_0937
theorem cbb9_0925 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 0 11) bb9_0925=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0926,cbb9_0937⟩
def bb9_0971 : Cover := .fork 5 2 bb9_0972 bb9_0975
theorem cbb9_0971 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 12) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 25 0) bb9_0971=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0972,cbb9_0975⟩
def bb9_0967 : Cover := .fork 6 1 bb9_0968 bb9_0971
theorem cbb9_0967 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 25 0) bb9_0967=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0968,cbb9_0971⟩
def bb9_0980 : Cover := .fork 1 2 bb9_0981 bb9_0984
theorem cbb9_0980 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 12) 25 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 2 2) 4 1) bb9_0980=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0981,cbb9_0984⟩
def bb9_0979 : Cover := .fork 4 1 bb9_0980 bb9_0989
theorem cbb9_0979 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 12) 25 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) 2 2) bb9_0979=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0980,cbb9_0989⟩
def bb9_0994 : Cover := .fork 1 3 bb9_0995 bb9_1000
theorem cbb9_0994 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 12) 25 1) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) bb9_0994=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0995,cbb9_1000⟩
def bb9_0978 : Cover := .fork 2 2 bb9_0979 bb9_0994
theorem cbb9_0978 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 12) 25 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) bb9_0978=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0979,cbb9_0994⟩
def bb9_0966 : Cover := .fork 25 0 bb9_0967 bb9_0978
theorem cbb9_0966 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) bb9_0966=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0967,cbb9_0978⟩
def bb9_0924 : Cover := .fork 0 11 bb9_0925 bb9_0966
theorem cbb9_0924 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 12) bb9_0924=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0925,cbb9_0966⟩
def bb9_1003 : Cover := .fork 6 1 bb9_1004 bb9_1007
theorem cbb9_1003 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 13) 24 0) bb9_1003=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1004,cbb9_1007⟩
def bb9_1013 : Cover := .fork 4 1 bb9_1014 bb9_1019
theorem cbb9_1013 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 13) 24 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 13) 2 2) bb9_1013=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1014,cbb9_1019⟩
def bb9_1012 : Cover := .fork 2 2 bb9_1013 bb9_1020
theorem cbb9_1012 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 13) 24 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 13) bb9_1012=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1013,cbb9_1020⟩
def bb9_1002 : Cover := .fork 24 0 bb9_1003 bb9_1012
theorem cbb9_1002 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 0 13) bb9_1002=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1003,cbb9_1012⟩
def bb9_1026 : Cover := .fork 6 1 bb9_1027 bb9_1030
theorem cbb9_1026 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 13) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 23 0) bb9_1026=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1027,cbb9_1030⟩
def bb9_1034 : Cover := .fork 4 1 bb9_1035 bb9_1040
theorem cbb9_1034 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 13) 0 14) 23 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) 2 2) bb9_1034=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1035,cbb9_1040⟩
def bb9_1033 : Cover := .fork 2 2 bb9_1034 bb9_1041
theorem cbb9_1033 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 13) 0 14) 23 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) bb9_1033=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1034,cbb9_1041⟩
def bb9_1025 : Cover := .fork 23 0 bb9_1026 bb9_1033
theorem cbb9_1025 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 13) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) bb9_1025=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1026,cbb9_1033⟩
def bb9_1001 : Cover := .fork 0 13 bb9_1002 bb9_1025
theorem cbb9_1001 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) bb9_1001=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1002,cbb9_1025⟩
def bb9_0923 : Cover := .fork 0 12 bb9_0924 bb9_1001
theorem cbb9_0923 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 1 4) bb9_0923=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0924,cbb9_1001⟩
def bb9_1047 : Cover := .fork 2 3 bb9_1048 bb9_1053
theorem cbb9_1047 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 1 5) 21 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 3 2) 0 12) 0 11) bb9_1047=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1048,cbb9_1053⟩
def bb9_1056 : Cover := .fork 2 3 bb9_1057 bb9_1062
theorem cbb9_1056 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 1 5) 21 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 3 2) 0 12) bb9_1056=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1057,cbb9_1062⟩
def bb9_1046 : Cover := .fork 0 11 bb9_1047 bb9_1056
theorem cbb9_1046 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 1 5) 21 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 3 2) 0 12) bb9_1046=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1047,cbb9_1056⟩
def bb9_1066 : Cover := .fork 2 3 bb9_1067 bb9_1072
theorem cbb9_1066 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 1 5) 21 1) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 3 2) 0 13) bb9_1066=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1067,cbb9_1072⟩
def bb9_1065 : Cover := .fork 0 13 bb9_1066 bb9_1073
theorem cbb9_1065 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 1 5) 21 1) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 3 2) bb9_1065=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1066,cbb9_1073⟩
def bb9_1045 : Cover := .fork 0 12 bb9_1046 bb9_1065
theorem cbb9_1045 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 1 5) 21 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) 3 2) bb9_1045=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1046,cbb9_1065⟩
def bb9_1078 : Cover := .fork 0 11 bb9_1079 bb9_1084
theorem cbb9_1078 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 1 5) 21 1) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) bb9_1078=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1079,cbb9_1084⟩
def bb9_1044 : Cover := .fork 3 2 bb9_1045 bb9_1078
theorem cbb9_1044 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 1 5) 21 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) bb9_1044=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1045,cbb9_1078⟩
def bb9_1042 : Cover := .fork 21 0 bb9_1043 bb9_1044
theorem cbb9_1042 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) bb9_1042=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1043,cbb9_1044⟩
def bb9_0922 : Cover := .fork 1 4 bb9_0923 bb9_1042
theorem cbb9_0922 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 14) bb9_0922=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0923,cbb9_1042⟩
def bb9_1087 : Cover := .fork 23 0 bb9_1088 bb9_1093
theorem cbb9_1087 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 17) 3 2) bb9_1087=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1088,cbb9_1093⟩
def bb9_1101 : Cover := .fork 2 3 bb9_1102 bb9_1107
theorem cbb9_1101 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 11) 0 15) 3 3) 19 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 17) 0 15) bb9_1101=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1102,cbb9_1107⟩

end
end KiwiLean.S0047.BaseCert
