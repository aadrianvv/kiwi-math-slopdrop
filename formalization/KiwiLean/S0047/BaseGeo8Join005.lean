import KiwiLean.S0047.BaseGeo8Join003
import KiwiLean.S0047.BaseGeo8Join004
import KiwiLean.S0047.BaseGeo8Part006
import KiwiLean.S0047.BaseGeo8Part007
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0778 : Cover := .fork 16 0 bb8_0779 bb8_0830
theorem cbb8_0778 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) bb8_0778=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0779,cbb8_0830⟩
def bb8_0944 : Cover := .fork 2 5 bb8_0945 bb8_0948
theorem cbb8_0944 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 2 5) (upperCut (upperCut (fun _=>tri 8) 0 8) 15 0) bb8_0944=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0945,cbb8_0948⟩
def bb8_0940 : Cover := .fork 2 4 bb8_0941 bb8_0944
theorem cbb8_0940 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) (upperCut (upperCut (fun _=>tri 8) 0 8) 15 0) bb8_0940=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0941,cbb8_0944⟩
def bb8_0953 : Cover := .fork 2 2 bb8_0954 bb8_0957
theorem cbb8_0953 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 2 3) 5 1) bb8_0953=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0954,cbb8_0957⟩
def bb8_0961 : Cover := .fork 3 2 bb8_0962 bb8_0967
theorem cbb8_0961 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) 5 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 2 3) 1 6) bb8_0961=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0962,cbb8_0967⟩
def bb8_0960 : Cover := .fork 1 6 bb8_0961 bb8_0968
theorem cbb8_0960 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) 5 2) (upperCut (upperCut (fun _=>tri 8) 0 8) 2 3) bb8_0960=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0961,cbb8_0968⟩
def bb8_0952 : Cover := .fork 5 1 bb8_0953 bb8_0960
theorem cbb8_0952 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) (upperCut (upperCut (fun _=>tri 8) 0 8) 2 3) bb8_0952=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0953,cbb8_0960⟩
def bb8_0951 : Cover := .fork 2 3 bb8_0952 bb8_0969
theorem cbb8_0951 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) (upperCut (fun _=>tri 8) 0 8) bb8_0951=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0952,cbb8_0969⟩
def bb8_0939 : Cover := .fork 15 0 bb8_0940 bb8_0951
theorem cbb8_0939 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) (upperCut (fun _=>tri 8) 0 8) bb8_0939=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0940,cbb8_0951⟩
def bb8_0777 : Cover := .fork 1 5 bb8_0778 bb8_0939
theorem cbb8_0777 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) (upperCut (fun _=>tri 8) 0 8) bb8_0777=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0778,cbb8_0939⟩
def bb8_0687 : Cover := .fork 13 0 bb8_0688 bb8_0777
theorem cbb8_0687 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) (upperCut (fun _=>tri 8) 0 8) bb8_0687=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0688,cbb8_0777⟩
def bb8_0575 : Cover := .fork 0 7 bb8_0576 bb8_0687
theorem cbb8_0575 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 7) (upperCut (fun _=>tri 8) 0 8) bb8_0575=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0576,cbb8_0687⟩
def bb8_0377 : Cover := .fork 0 6 bb8_0378 bb8_0575
theorem cbb8_0377 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (fun _=>tri 8) 0 8) bb8_0377=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0378,cbb8_0575⟩
def bb8_0980 : Cover := .fork 12 0 bb8_0981 bb8_0984
theorem cbb8_0980 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) 0 16) 2 2) bb8_0980=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0981,cbb8_0984⟩
def bb8_0989 : Cover := .fork 0 13 bb8_0990 bb8_0995
theorem cbb8_0989 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) 0 16) bb8_0989=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0990,cbb8_0995⟩
def bb8_0979 : Cover := .fork 2 2 bb8_0980 bb8_0989
theorem cbb8_0979 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) 0 16) bb8_0979=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0980,cbb8_0989⟩
def bb8_1000 : Cover := .fork 11 0 bb8_1001 bb8_1006
theorem cbb8_1000 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 0 17) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) bb8_1000=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1001,cbb8_1006⟩
def bb8_0998 : Cover := .fork 4 1 bb8_0999 bb8_1000
theorem cbb8_0998 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 0 17) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) bb8_0998=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0999,cbb8_1000⟩
def bb8_0978 : Cover := .fork 0 16 bb8_0979 bb8_0998
theorem cbb8_0978 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) bb8_0978=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0979,cbb8_0998⟩
def bb8_1013 : Cover := .fork 1 3 bb8_1014 bb8_1019
theorem cbb8_1013 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 0 10) 0 9) bb8_1013=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1014,cbb8_1019⟩
def bb8_1011 : Cover := .fork 6 2 bb8_1012 bb8_1013
theorem cbb8_1011 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 0 10) 0 9) bb8_1011=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1012,cbb8_1013⟩
def bb8_1022 : Cover := .fork 5 2 bb8_1023 bb8_1024
theorem cbb8_1022 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 0 10) bb8_1022=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1023,cbb8_1024⟩
def bb8_1010 : Cover := .fork 0 9 bb8_1011 bb8_1022
theorem cbb8_1010 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 0 10) bb8_1010=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1011,cbb8_1022⟩
def bb8_1009 : Cover := .fork 0 10 bb8_1010 bb8_1029
theorem cbb8_1009 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) bb8_1009=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1010,cbb8_1029⟩
def bb8_1007 : Cover := .fork 8 1 bb8_1008 bb8_1009
theorem cbb8_1007 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) bb8_1007=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1008,cbb8_1009⟩
def bb8_0977 : Cover := .fork 3 2 bb8_0978 bb8_1007
theorem cbb8_0977 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) bb8_0977=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0978,cbb8_1007⟩
def bb8_1034 : Cover := .fork 0 9 bb8_1035 bb8_1038
theorem cbb8_1034 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 1 6) 0 10) bb8_1034=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1035,cbb8_1038⟩
def bb8_1041 : Cover := .fork 0 11 bb8_1042 bb8_1045
theorem cbb8_1041 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 1 6) bb8_1041=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1042,cbb8_1045⟩
def bb8_1033 : Cover := .fork 0 10 bb8_1034 bb8_1041
theorem cbb8_1033 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 1 6) bb8_1033=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1034,cbb8_1041⟩
def bb8_1049 : Cover := .fork 0 9 bb8_1050 bb8_1053
theorem cbb8_1049 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 0 10) bb8_1049=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1050,cbb8_1053⟩
def bb8_1056 : Cover := .fork 0 11 bb8_1057 bb8_1060
theorem cbb8_1056 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 7) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) bb8_1056=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1057,cbb8_1060⟩
def bb8_1048 : Cover := .fork 0 10 bb8_1049 bb8_1056
theorem cbb8_1048 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) bb8_1048=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1049,cbb8_1056⟩
def bb8_1032 : Cover := .fork 1 6 bb8_1033 bb8_1048
theorem cbb8_1032 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) bb8_1032=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1033,cbb8_1048⟩
def bb8_1031 : Cover := .fork 0 12 bb8_1032 bb8_1063
theorem cbb8_1031 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) bb8_1031=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1032,cbb8_1063⟩
def bb8_1070 : Cover := .fork 1 8 bb8_1071 bb8_1074
theorem cbb8_1070 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 8) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 0 10) 0 9) bb8_1070=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1071,cbb8_1074⟩
def bb8_1069 : Cover := .fork 0 9 bb8_1070 bb8_1077
theorem cbb8_1069 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 8) 5 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 0 10) bb8_1069=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1070,cbb8_1077⟩
def bb8_1068 : Cover := .fork 0 10 bb8_1069 bb8_1082
theorem cbb8_1068 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 8) 5 2) (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) bb8_1068=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1069,cbb8_1082⟩
def bb8_1066 : Cover := .fork 5 1 bb8_1067 bb8_1068
theorem cbb8_1066 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 8) (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) bb8_1066=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1067,cbb8_1068⟩
def bb8_1030 : Cover := .fork 1 7 bb8_1031 bb8_1066
theorem cbb8_1030 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) bb8_1030=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1031,cbb8_1066⟩
def bb8_0976 : Cover := .fork 1 5 bb8_0977 bb8_1030
theorem cbb8_0976 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 9) (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) bb8_0976=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0977,cbb8_1030⟩
def bb8_1091 : Cover := .fork 1 2 bb8_1092 bb8_1095
theorem cbb8_1091 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 24 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) 0 11) 0 9) bb8_1091=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1092,cbb8_1095⟩
def bb8_1090 : Cover := .fork 0 9 bb8_1091 bb8_1098
theorem cbb8_1090 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 24 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) 0 11) bb8_1090=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1091,cbb8_1098⟩
def bb8_1088 : Cover := .fork 24 0 bb8_1089 bb8_1090
theorem cbb8_1088 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) 0 11) bb8_1088=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1089,cbb8_1090⟩
def bb8_1103 : Cover := .fork 0 12 bb8_1104 bb8_1109
theorem cbb8_1103 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 0 12) 21 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) bb8_1103=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1104,cbb8_1109⟩
def bb8_1101 : Cover := .fork 21 0 bb8_1102 bb8_1103
theorem cbb8_1101 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) bb8_1101=true := Bool.and_eq_true_iff.mpr ⟨cbb8_1102,cbb8_1103⟩

end
end KiwiLean.S0047.BaseCert
