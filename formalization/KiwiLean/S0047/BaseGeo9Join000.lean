import KiwiLean.S0047.BaseGeo9Part000
import KiwiLean.S0047.BaseGeo9Part001
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0012 : Cover := .fork 0 25 bb9_0013 bb9_0014
theorem cbb9_0012 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) 4 1) bb9_0012=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0013,cbb9_0014⟩
def bb9_0010 : Cover := .fork 2 4 bb9_0011 bb9_0012
theorem cbb9_0010 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) 4 1) bb9_0010=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0011,cbb9_0012⟩
def bb9_0021 : Cover := .fork 0 26 bb9_0022 bb9_0025
theorem cbb9_0021 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 2) 0 26) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) bb9_0021=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0022,cbb9_0025⟩
def bb9_0019 : Cover := .fork 0 25 bb9_0020 bb9_0021
theorem cbb9_0019 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) bb9_0019=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0020,cbb9_0021⟩
def bb9_0009 : Cover := .fork 4 1 bb9_0010 bb9_0019
theorem cbb9_0009 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) bb9_0009=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0010,cbb9_0019⟩
def bb9_0008 : Cover := .fork 0 27 bb9_0009 bb9_0028
theorem cbb9_0008 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) bb9_0008=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0009,cbb9_0028⟩
def bb9_0007 : Cover := .fork 0 30 bb9_0008 bb9_0031
theorem cbb9_0007 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) bb9_0007=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0008,cbb9_0031⟩
def bb9_0006 : Cover := .fork 3 2 bb9_0007 bb9_0034
theorem cbb9_0006 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) bb9_0006=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0007,cbb9_0034⟩
def bb9_0041 : Cover := .fork 1 13 bb9_0042 bb9_0045
theorem cbb9_0041 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 1 11) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) bb9_0041=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0042,cbb9_0045⟩
def bb9_0037 : Cover := .fork 3 2 bb9_0038 bb9_0041
theorem cbb9_0037 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) bb9_0037=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0038,cbb9_0041⟩
def bb9_0005 : Cover := .fork 1 10 bb9_0006 bb9_0037
theorem cbb9_0005 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) bb9_0005=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0006,cbb9_0037⟩
def bb9_0054 : Cover := .fork 7 0 bb9_0055 bb9_0058
theorem cbb9_0054 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 5 2) 0 26) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) 1 9) 1 6) 1 4) bb9_0054=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0055,cbb9_0058⟩
def bb9_0053 : Cover := .fork 1 4 bb9_0054 bb9_0061
theorem cbb9_0053 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 5 2) 0 26) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) 1 9) 1 6) bb9_0053=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0054,cbb9_0061⟩
def bb9_0051 : Cover := .fork 0 25 bb9_0052 bb9_0053
theorem cbb9_0051 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) 1 9) 1 6) bb9_0051=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0052,cbb9_0053⟩
def bb9_0050 : Cover := .fork 1 6 bb9_0051 bb9_0062
theorem cbb9_0050 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) 1 9) bb9_0050=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0051,cbb9_0062⟩
def bb9_0049 : Cover := .fork 1 9 bb9_0050 bb9_0063
theorem cbb9_0049 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) bb9_0049=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0050,cbb9_0063⟩
def bb9_0071 : Cover := .fork 7 0 bb9_0072 bb9_0075
theorem cbb9_0071 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 20) 8 0) bb9_0071=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0072,cbb9_0075⟩
def bb9_0078 : Cover := .fork 9 0 bb9_0079 bb9_0082
theorem cbb9_0078 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 18) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 20) bb9_0078=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0079,cbb9_0082⟩
def bb9_0070 : Cover := .fork 8 0 bb9_0071 bb9_0078
theorem cbb9_0070 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 20) bb9_0070=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0071,cbb9_0078⟩
def bb9_0066 : Cover := .fork 0 17 bb9_0067 bb9_0070
theorem cbb9_0066 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 20) bb9_0066=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0067,cbb9_0070⟩
def bb9_0087 : Cover := .fork 7 0 bb9_0088 bb9_0091
theorem cbb9_0087 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 23) 8 0) bb9_0087=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0088,cbb9_0091⟩
def bb9_0086 : Cover := .fork 8 0 bb9_0087 bb9_0094
theorem cbb9_0086 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 23) bb9_0086=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0087,cbb9_0094⟩
def bb9_0099 : Cover := .fork 0 24 bb9_0100 bb9_0103
theorem cbb9_0099 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 25) 2 3) bb9_0099=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0100,cbb9_0103⟩
def bb9_0098 : Cover := .fork 2 3 bb9_0099 bb9_0106
theorem cbb9_0098 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 25) bb9_0098=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0099,cbb9_0106⟩
def bb9_0108 : Cover := .fork 1 3 bb9_0109 bb9_0112
theorem cbb9_0108 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) 0 26) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 1 4) bb9_0108=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0109,cbb9_0112⟩
def bb9_0107 : Cover := .fork 1 4 bb9_0108 bb9_0115
theorem cbb9_0107 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) 0 26) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) bb9_0107=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0108,cbb9_0115⟩
def bb9_0097 : Cover := .fork 0 25 bb9_0098 bb9_0107
theorem cbb9_0097 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) bb9_0097=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0098,cbb9_0107⟩
def bb9_0085 : Cover := .fork 0 23 bb9_0086 bb9_0097
theorem cbb9_0085 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) bb9_0085=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0086,cbb9_0097⟩
def bb9_0065 : Cover := .fork 0 20 bb9_0066 bb9_0085
theorem cbb9_0065 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) bb9_0065=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0066,cbb9_0085⟩
def bb9_0064 : Cover := .fork 3 3 bb9_0065 bb9_0116
theorem cbb9_0064 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) bb9_0064=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0065,cbb9_0116⟩
def bb9_0048 : Cover := .fork 6 1 bb9_0049 bb9_0064
theorem cbb9_0048 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) bb9_0048=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0049,cbb9_0064⟩
def bb9_0004 : Cover := .fork 5 1 bb9_0005 bb9_0048
theorem cbb9_0004 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) bb9_0004=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0005,cbb9_0048⟩
def bb9_0120 : Cover := .fork 1 9 bb9_0121 bb9_0124
theorem cbb9_0120 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 7 0) 1 11) 3 3) bb9_0120=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0121,cbb9_0124⟩
def bb9_0119 : Cover := .fork 3 3 bb9_0120 bb9_0127
theorem cbb9_0119 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 7 0) 1 11) bb9_0119=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0120,cbb9_0127⟩
def bb9_0118 : Cover := .fork 1 11 bb9_0119 bb9_0132
theorem cbb9_0118 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 7 0) bb9_0118=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0119,cbb9_0132⟩
def bb9_0117 : Cover := .fork 7 0 bb9_0118 bb9_0133
theorem cbb9_0117 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) bb9_0117=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0118,cbb9_0133⟩
def bb9_0003 : Cover := .fork 2 5 bb9_0004 bb9_0117
theorem cbb9_0003 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) bb9_0003=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0004,cbb9_0117⟩
def bb9_0140 : Cover := .fork 6 2 bb9_0141 bb9_0144
theorem cbb9_0140 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 3 6) 0 10) bb9_0140=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0141,cbb9_0144⟩
def bb9_0139 : Cover := .fork 0 10 bb9_0140 bb9_0149
theorem cbb9_0139 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 3 6) bb9_0139=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0140,cbb9_0149⟩
def bb9_0159 : Cover := .fork 5 3 bb9_0160 bb9_0165
theorem cbb9_0159 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 4 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 3 7) 4 6) bb9_0159=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0160,cbb9_0165⟩
def bb9_0166 : Cover := .fork 1 8 bb9_0167 bb9_0168
theorem cbb9_0166 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 4 6) 4 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 3 7) bb9_0166=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0167,cbb9_0168⟩
def bb9_0158 : Cover := .fork 4 6 bb9_0159 bb9_0166
theorem cbb9_0158 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 4 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 3 7) bb9_0158=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0159,cbb9_0166⟩
def bb9_0154 : Cover := .fork 4 5 bb9_0155 bb9_0158
theorem cbb9_0154 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 3 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 3 7) bb9_0154=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0155,cbb9_0158⟩
def bb9_0175 : Cover := .fork 4 3 bb9_0176 bb9_0177
theorem cbb9_0175 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 4 4) 3 8) bb9_0175=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0176,cbb9_0177⟩
def bb9_0174 : Cover := .fork 3 8 bb9_0175 bb9_0182
theorem cbb9_0174 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 4 4) bb9_0174=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0175,cbb9_0182⟩

end
end KiwiLean.S0047.BaseCert
