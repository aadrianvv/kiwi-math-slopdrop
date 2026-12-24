import KiwiLean.S0047.BaseGeo8Part000
import KiwiLean.S0047.BaseGeo8Part001
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0008 : Cover := .fork 4 1 bb8_0009 bb8_0010
theorem cbb8_0008 : checkTree 8 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 1 10) 3 2) 1 9) bb8_0008=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0009,cbb8_0010⟩
def bb8_0015 : Cover := .fork 0 12 bb8_0016 bb8_0021
theorem cbb8_0015 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 1 10) 3 2) bb8_0015=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0016,cbb8_0021⟩
def bb8_0007 : Cover := .fork 1 9 bb8_0008 bb8_0015
theorem cbb8_0007 : checkTree 8 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 1 10) 3 2) bb8_0007=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0008,cbb8_0015⟩
def bb8_0006 : Cover := .fork 3 2 bb8_0007 bb8_0024
theorem cbb8_0006 : checkTree 8 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 1 10) bb8_0006=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0007,cbb8_0024⟩
def bb8_0029 : Cover := .fork 4 1 bb8_0030 bb8_0031
theorem cbb8_0029 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 5) 0 13) bb8_0029=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0030,cbb8_0031⟩
def bb8_0042 : Cover := .fork 1 13 bb8_0043 bb8_0046
theorem cbb8_0042 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 1 11) 0 14) 1 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 5) bb8_0042=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0043,cbb8_0046⟩
def bb8_0036 : Cover := .fork 1 12 bb8_0037 bb8_0042
theorem cbb8_0036 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 1 11) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 5) bb8_0036=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0037,cbb8_0042⟩
def bb8_0028 : Cover := .fork 0 13 bb8_0029 bb8_0036
theorem cbb8_0028 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 5) bb8_0028=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0029,cbb8_0036⟩
def bb8_0052 : Cover := .fork 1 11 bb8_0053 bb8_0056
theorem cbb8_0052 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 1 11) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 7) bb8_0052=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0053,cbb8_0056⟩
def bb8_0051 : Cover := .fork 2 7 bb8_0052 bb8_0059
theorem cbb8_0051 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 1 11) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) bb8_0051=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0052,cbb8_0059⟩
def bb8_0027 : Cover := .fork 2 5 bb8_0028 bb8_0051
theorem cbb8_0027 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) bb8_0027=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0028,cbb8_0051⟩
def bb8_0005 : Cover := .fork 1 10 bb8_0006 bb8_0027
theorem cbb8_0005 : checkTree 8 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) bb8_0005=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0006,cbb8_0027⟩
def bb8_0065 : Cover := .fork 4 1 bb8_0066 bb8_0069
theorem cbb8_0065 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 0 11) bb8_0065=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0066,cbb8_0069⟩
def bb8_0064 : Cover := .fork 0 11 bb8_0065 bb8_0072
theorem cbb8_0064 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) bb8_0064=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0065,cbb8_0072⟩
def bb8_0004 : Cover := .fork 3 3 bb8_0005 bb8_0064
theorem cbb8_0004 : checkTree 8 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) bb8_0004=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0005,cbb8_0064⟩
def bb8_0075 : Cover := .fork 0 11 bb8_0076 bb8_0081
theorem cbb8_0075 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 5 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) bb8_0075=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0076,cbb8_0081⟩
def bb8_0003 : Cover := .fork 5 1 bb8_0004 bb8_0075
theorem cbb8_0003 : checkTree 8 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) bb8_0003=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0004,cbb8_0075⟩
def bb8_0086 : Cover := .fork 0 23 bb8_0087 bb8_0088
theorem cbb8_0086 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 0 15) 0 19) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 6 0) 2 3) bb8_0086=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0087,cbb8_0088⟩
def bb8_0085 : Cover := .fork 2 3 bb8_0086 bb8_0093
theorem cbb8_0085 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 0 15) 0 19) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 6 0) bb8_0085=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0086,cbb8_0093⟩
def bb8_0083 : Cover := .fork 0 18 bb8_0084 bb8_0085
theorem cbb8_0083 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 0 15) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 6 0) bb8_0083=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0084,cbb8_0085⟩
def bb8_0098 : Cover := .fork 1 7 bb8_0099 bb8_0100
theorem cbb8_0098 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 0 15) 6 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 0 19) 1 9) bb8_0098=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0099,cbb8_0100⟩
def bb8_0097 : Cover := .fork 1 9 bb8_0098 bb8_0105
theorem cbb8_0097 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 0 15) 6 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 0 19) bb8_0097=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0098,cbb8_0105⟩
def bb8_0118 : Cover := .fork 0 20 bb8_0119 bb8_0122
theorem cbb8_0118 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 0 20) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 0 21) 2 2) bb8_0118=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0119,cbb8_0122⟩
def bb8_0117 : Cover := .fork 2 2 bb8_0118 bb8_0125
theorem cbb8_0117 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 0 20) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 0 21) bb8_0117=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0118,cbb8_0125⟩
def bb8_0116 : Cover := .fork 0 21 bb8_0117 bb8_0126
theorem cbb8_0116 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 0 20) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) bb8_0116=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0117,cbb8_0126⟩
def bb8_0110 : Cover := .fork 1 4 bb8_0111 bb8_0116
theorem cbb8_0110 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 0 20) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) bb8_0110=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0111,cbb8_0116⟩
def bb8_0096 : Cover := .fork 0 19 bb8_0097 bb8_0110
theorem cbb8_0096 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 0 15) 6 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) bb8_0096=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0097,cbb8_0110⟩
def bb8_0130 : Cover := .fork 0 18 bb8_0131 bb8_0132
theorem cbb8_0130 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) 9 0) 0 20) bb8_0130=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0131,cbb8_0132⟩
def bb8_0137 : Cover := .fork 0 22 bb8_0138 bb8_0141
theorem cbb8_0137 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) 9 0) bb8_0137=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0138,cbb8_0141⟩
def bb8_0129 : Cover := .fork 0 20 bb8_0130 bb8_0137
theorem cbb8_0129 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) 9 0) bb8_0129=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0130,cbb8_0137⟩
def bb8_0145 : Cover := .fork 0 20 bb8_0146 bb8_0149
theorem cbb8_0145 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) 2 2) bb8_0145=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0146,cbb8_0149⟩
def bb8_0144 : Cover := .fork 2 2 bb8_0145 bb8_0152
theorem cbb8_0144 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) 9 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) bb8_0144=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0145,cbb8_0152⟩
def bb8_0128 : Cover := .fork 9 0 bb8_0129 bb8_0144
theorem cbb8_0128 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) bb8_0128=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0129,cbb8_0144⟩
def bb8_0127 : Cover := .fork 1 5 bb8_0128 bb8_0155
theorem cbb8_0127 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) bb8_0127=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0128,cbb8_0155⟩
def bb8_0095 : Cover := .fork 8 0 bb8_0096 bb8_0127
theorem cbb8_0095 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 0 15) 6 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) bb8_0095=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0096,cbb8_0127⟩
def bb8_0164 : Cover := .fork 0 19 bb8_0165 bb8_0170
theorem cbb8_0164 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 0 18) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) 3 2) bb8_0164=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0165,cbb8_0170⟩
def bb8_0160 : Cover := .fork 0 17 bb8_0161 bb8_0164
theorem cbb8_0160 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) 3 2) bb8_0160=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0161,cbb8_0164⟩
def bb8_0174 : Cover := .fork 0 15 bb8_0175 bb8_0180
theorem cbb8_0174 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 3 3) 8 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) 0 16) bb8_0174=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0175,cbb8_0180⟩
def bb8_0172 : Cover := .fork 8 0 bb8_0173 bb8_0174
theorem cbb8_0172 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) 0 16) bb8_0172=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0173,cbb8_0174⟩
def bb8_0171 : Cover := .fork 0 16 bb8_0172 bb8_0181
theorem cbb8_0171 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) bb8_0171=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0172,cbb8_0181⟩
def bb8_0159 : Cover := .fork 3 2 bb8_0160 bb8_0171
theorem cbb8_0159 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) bb8_0159=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0160,cbb8_0171⟩
def bb8_0158 : Cover := .fork 2 4 bb8_0159 bb8_0182
theorem cbb8_0158 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) bb8_0158=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0159,cbb8_0182⟩
def bb8_0094 : Cover := .fork 2 3 bb8_0095 bb8_0158
theorem cbb8_0094 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 0 15) 6 1) (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) bb8_0094=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0095,cbb8_0158⟩
def bb8_0082 : Cover := .fork 6 0 bb8_0083 bb8_0094
theorem cbb8_0082 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 0 15) (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) bb8_0082=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0083,cbb8_0094⟩
def bb8_0002 : Cover := .fork 0 14 bb8_0003 bb8_0082
theorem cbb8_0002 : checkTree 8 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) bb8_0002=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0003,cbb8_0082⟩

end
end KiwiLean.S0047.BaseCert
