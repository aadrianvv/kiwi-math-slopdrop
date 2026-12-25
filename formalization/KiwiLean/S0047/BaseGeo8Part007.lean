import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_1024 : Cover := (.fork 1 3 (.fork 7 2 (.four [5,3,3,2,2,2,2,1,1]) (.four [5,3,3,3,3,2,1,1])) (.four [4,3,3,3,2,2,2,1,1]))
theorem cbb8_1024 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) 0 10) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 0 10) bb8_1024=true := by decide +kernel
def bb8_1029 : Cover := (.four [3,3,3,3,2,2,2,2,1])
theorem cbb8_1029 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) bb8_1029=true := by decide +kernel
def bb8_1035 : Cover := (.fork 5 2 (.four [5,3,2,2,2,2,2,2,1]) (.four [5,3,3,3,2,2,1,1,1]))
theorem cbb8_1035 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 1 6) 0 10) 0 9) bb8_1035=true := by decide +kernel
def bb8_1038 : Cover := (.fork 4 2 (.four [5,3,2,2,2,2,2,2,1]) (.four [6,3,3,2,2,2,1,1,1]))
theorem cbb8_1038 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 1 6) 0 10) bb8_1038=true := by decide +kernel
def bb8_1042 : Cover := (.fork 4 2 (.four [5,3,2,2,2,2,2,2,1]) (.four [7,3,3,2,2,1,1,1,1]))
theorem cbb8_1042 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 1 6) 0 11) bb8_1042=true := by decide +kernel
def bb8_1045 : Cover := (.fork 3 2 (.four [5,3,2,2,2,2,2,2,1]) (.four [8,3,2,2,2,1,1,1,1]))
theorem cbb8_1045 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 0 11) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 1 6) bb8_1045=true := by decide +kernel
def bb8_1050 : Cover := (.fork 4 2 (.four [5,3,2,2,2,2,2,2,1]) (.four [6,3,3,2,2,2,1,1,1]))
theorem cbb8_1050 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 0 10) 0 9) bb8_1050=true := by decide +kernel
def bb8_1053 : Cover := (.fork 4 2 (.four [5,3,2,2,2,2,2,2,1]) (.four [7,3,3,2,2,1,1,1,1]))
theorem cbb8_1053 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 7) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 0 10) bb8_1053=true := by decide +kernel
def bb8_1057 : Cover := (.fork 3 2 (.four [5,3,2,2,2,2,2,2,1]) (.four [8,3,2,2,2,1,1,1,1]))
theorem cbb8_1057 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 7) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) 0 11) bb8_1057=true := by decide +kernel
def bb8_1060 : Cover := (.fork 3 2 (.four [8,2,2,2,2,2,1,1,1]) (.four [9,3,2,2,1,1,1,1,1]))
theorem cbb8_1060 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 7) 0 11) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) 0 12) bb8_1060=true := by decide +kernel
def bb8_1063 : Cover := (.fork 5 1 (.four [13,1,1,1,1,1,1,1,1]) (.four [7,3,2,2,2,2,1,1,1]))
theorem cbb8_1063 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 0 13) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 7) bb8_1063=true := by decide +kernel
def bb8_1067 : Cover := (.four [10,4,1,1,1,1,1,1,1])
theorem cbb8_1067 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 5 1) bb8_1067=true := by decide +kernel
def bb8_1071 : Cover := (.fork 4 2 (.four [5,3,2,2,2,2,2,2,1]) (.four [7,3,3,2,2,1,1,1,1]))
theorem cbb8_1071 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 8) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 0 10) 0 9) 1 8) bb8_1071=true := by decide +kernel
def bb8_1074 : Cover := (.fork 3 2 (.four [5,3,2,2,2,2,2,2,1]) (.four [8,3,2,2,2,1,1,1,1]))
theorem cbb8_1074 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 8) 5 2) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 0 10) 0 9) bb8_1074=true := by decide +kernel
def bb8_1077 : Cover := (.fork 3 2 (.fork 2 2 (.four [5,3,2,2,2,2,2,1,1,1]) (.four [8,2,2,2,2,2,1,1,1])) (.four [8,3,2,2,2,1,1,1,1]))
theorem cbb8_1077 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 8) 5 2) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 0 10) bb8_1077=true := by decide +kernel
def bb8_1082 : Cover := (.four [7,3,2,2,2,2,1,1,1])
theorem cbb8_1082 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 1 6) 1 8) 5 2) 0 11) (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) bb8_1082=true := by decide +kernel
def bb8_1089 : Cover := (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1089 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) 0 11) 24 0) bb8_1089=true := by decide +kernel
def bb8_1092 : Cover := (.fork 2 1 (.one [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1092 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 24 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) 0 11) 0 9) 1 2) bb8_1092=true := by decide +kernel
def bb8_1095 : Cover := (.fork 1 3 (.one [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1095 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 24 1) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) 0 11) 0 9) bb8_1095=true := by decide +kernel
def bb8_1098 : Cover := (.fork 25 0 (.one [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1098 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 24 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) 0 11) bb8_1098=true := by decide +kernel
def bb8_1102 : Cover := (.four [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1102 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) 21 0) bb8_1102=true := by decide +kernel
def bb8_1104 : Cover := (.fork 1 2 (.fork 2 1 (.one [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1104 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 0 12) 21 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) 0 12) bb8_1104=true := by decide +kernel
def bb8_1109 : Cover := (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1109 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 0 12) 21 1) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 14) bb8_1109=true := by decide +kernel
def bb8_1111 : Cover := (.fork 18 0 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1111 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) 0 17) bb8_1111=true := by decide +kernel
def bb8_1114 : Cover := (.fork 1 2 (.fork 0 19 (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1114 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 0 15) 0 18) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 1 4) bb8_1114=true := by decide +kernel
def bb8_1122 : Cover := (.fork 0 9 (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1122 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 0 12) 1 7) 0 10) bb8_1122=true := by decide +kernel
def bb8_1125 : Cover := (.fork 0 11 (.four [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1125 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 0 12) 1 7) bb8_1125=true := by decide +kernel
def bb8_1128 : Cover := (.fork 16 0 (.four [10,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1128 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 0 12) bb8_1128=true := by decide +kernel
def bb8_1133 : Cover := (.fork 1 7 (.four [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1133 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 0 14) 0 13) bb8_1133=true := by decide +kernel
def bb8_1136 : Cover := (.fork 1 6 (.four [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1136 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) 0 13) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) 0 14) bb8_1136=true := by decide +kernel
def bb8_1139 : Cover := (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1139 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 1 5) 0 13) 0 15) (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 4 1) bb8_1139=true := by decide +kernel
def bb8_1144 : Cover := (.fork 5 1 (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1144 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) 8 1) 6 1) bb8_1144=true := by decide +kernel
def bb8_1147 : Cover := (.fork 7 1 (.four [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1147 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) 8 1) bb8_1147=true := by decide +kernel
def bb8_1151 : Cover := (.fork 9 1 (.four [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb8_1151 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) 10 1) bb8_1151=true := by decide +kernel
def bb8_1156 : Cover := (.fork 11 1 (.four [2,2,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [2,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb8_1156 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 8 2) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) 0 9) 12 1) bb8_1156=true := by decide +kernel
def bb8_1159 : Cover := (.fork 1 2 (.one [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1]) (.fork 1 3 (.one [3,2,2,2,2,2,2,2,2,2,2,2,2,1]) (.four [4,2,2,2,2,2,2,2,2,1])))
theorem cbb8_1159 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 13 1) 4 2) 8 2) 10 2) 12 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 2 2) 0 11) 1 4) 0 9) bb8_1159=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
