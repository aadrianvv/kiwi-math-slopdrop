import KiwiLean.S0047.BaseGeo9Join022
import KiwiLean.S0047.BaseGeo9Part028
import KiwiLean.S0047.BaseGeo9Part029
import KiwiLean.S0047.BaseGeo9Part030
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4054 : Cover := .fork 10 1 bb9_4055 bb9_4064
theorem cbb9_4054 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 5 2) bb9_4054=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4055,cbb9_4064⟩
def bb9_4076 : Cover := .fork 10 1 bb9_4077 bb9_4080
theorem cbb9_4076 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 3 3) bb9_4076=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4077,cbb9_4080⟩
def bb9_4075 : Cover := .fork 3 3 bb9_4076 bb9_4085
theorem cbb9_4075 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) bb9_4075=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4076,cbb9_4085⟩
def bb9_4053 : Cover := .fork 5 2 bb9_4054 bb9_4075
theorem cbb9_4053 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) bb9_4053=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4054,cbb9_4075⟩
def bb9_4021 : Cover := .fork 4 2 bb9_4022 bb9_4053
theorem cbb9_4021 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) bb9_4021=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4022,cbb9_4053⟩
def bb9_4094 : Cover := .fork 0 9 bb9_4095 bb9_4098
theorem cbb9_4094 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 3 2) 2 2) 11 1) bb9_4094=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4095,cbb9_4098⟩
def bb9_4093 : Cover := .fork 11 1 bb9_4094 bb9_4101
theorem cbb9_4093 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 3 2) 2 2) bb9_4093=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4094,cbb9_4101⟩
def bb9_4106 : Cover := .fork 0 9 bb9_4107 bb9_4112
theorem cbb9_4106 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 3 2) bb9_4106=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4107,cbb9_4112⟩
def bb9_4092 : Cover := .fork 2 2 bb9_4093 bb9_4106
theorem cbb9_4092 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 3 2) bb9_4092=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4093,cbb9_4106⟩
def bb9_4116 : Cover := .fork 0 9 bb9_4117 bb9_4120
theorem cbb9_4116 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 10 1) bb9_4116=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4117,cbb9_4120⟩
def bb9_4115 : Cover := .fork 10 1 bb9_4116 bb9_4123
theorem cbb9_4115 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) bb9_4115=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4116,cbb9_4123⟩
def bb9_4091 : Cover := .fork 3 2 bb9_4092 bb9_4115
theorem cbb9_4091 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) bb9_4091=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4092,cbb9_4115⟩
def bb9_4128 : Cover := .fork 0 9 bb9_4129 bb9_4132
theorem cbb9_4128 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 4 2) 10 1) bb9_4128=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4129,cbb9_4132⟩
def bb9_4127 : Cover := .fork 10 1 bb9_4128 bb9_4135
theorem cbb9_4127 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 4 2) bb9_4127=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4128,cbb9_4135⟩
def bb9_4136 : Cover := .fork 3 3 bb9_4137 bb9_4142
theorem cbb9_4136 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 4) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) bb9_4136=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4137,cbb9_4142⟩
def bb9_4126 : Cover := .fork 4 2 bb9_4127 bb9_4136
theorem cbb9_4126 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) bb9_4126=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4127,cbb9_4136⟩
def bb9_4090 : Cover := .fork 2 3 bb9_4091 bb9_4126
theorem cbb9_4090 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) bb9_4090=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4091,cbb9_4126⟩
def bb9_4020 : Cover := .fork 1 7 bb9_4021 bb9_4090
theorem cbb9_4020 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) bb9_4020=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4021,cbb9_4090⟩
def bb9_4145 : Cover := .fork 18 0 bb9_4146 bb9_4147
theorem cbb9_4145 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 9 1) bb9_4145=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4146,cbb9_4147⟩
def bb9_4158 : Cover := .fork 2 6 bb9_4159 bb9_4164
theorem cbb9_4158 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 0 7) 4 2) bb9_4158=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4159,cbb9_4164⟩
def bb9_4154 : Cover := .fork 2 5 bb9_4155 bb9_4158
theorem cbb9_4154 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 0 7) 4 2) bb9_4154=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4155,cbb9_4158⟩
def bb9_4153 : Cover := .fork 4 2 bb9_4154 bb9_4165
theorem cbb9_4153 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 0 7) bb9_4153=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4154,cbb9_4165⟩
def bb9_4172 : Cover := .fork 1 7 bb9_4173 bb9_4178
theorem cbb9_4172 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 2 5) 4 2) bb9_4172=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4173,cbb9_4178⟩
def bb9_4171 : Cover := .fork 4 2 bb9_4172 bb9_4179
theorem cbb9_4171 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 2 5) bb9_4171=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4172,cbb9_4179⟩
def bb9_4170 : Cover := .fork 2 5 bb9_4171 bb9_4180
theorem cbb9_4170 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) bb9_4170=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4171,cbb9_4180⟩
def bb9_4152 : Cover := .fork 0 7 bb9_4153 bb9_4170
theorem cbb9_4152 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) bb9_4152=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4153,cbb9_4170⟩
def bb9_4144 : Cover := .fork 9 1 bb9_4145 bb9_4152
theorem cbb9_4144 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) bb9_4144=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4145,cbb9_4152⟩
def bb9_4190 : Cover := .fork 1 8 bb9_4191 bb9_4196
theorem cbb9_4190 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 5) 4 2) 0 9) bb9_4190=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4191,cbb9_4196⟩
def bb9_4186 : Cover := .fork 1 7 bb9_4187 bb9_4190
theorem cbb9_4186 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 5) 4 2) 0 9) bb9_4186=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4187,cbb9_4190⟩
def bb9_4185 : Cover := .fork 0 9 bb9_4186 bb9_4197
theorem cbb9_4185 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 5) 4 2) bb9_4185=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4186,cbb9_4197⟩
def bb9_4184 : Cover := .fork 4 2 bb9_4185 bb9_4202
theorem cbb9_4184 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 5) bb9_4184=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4185,cbb9_4202⟩
def bb9_4204 : Cover := .fork 4 2 bb9_4205 bb9_4210
theorem cbb9_4204 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 1 7) bb9_4204=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4205,cbb9_4210⟩
def bb9_4203 : Cover := .fork 1 7 bb9_4204 bb9_4211
theorem cbb9_4203 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) bb9_4203=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4204,cbb9_4211⟩
def bb9_4183 : Cover := .fork 2 5 bb9_4184 bb9_4203
theorem cbb9_4183 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) bb9_4183=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4184,cbb9_4203⟩
def bb9_4143 : Cover := .fork 0 8 bb9_4144 bb9_4183
theorem cbb9_4143 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) bb9_4143=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4144,cbb9_4183⟩
def bb9_4019 : Cover := .fork 2 4 bb9_4020 bb9_4143
theorem cbb9_4019 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) bb9_4019=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4020,cbb9_4143⟩
def bb9_3849 : Cover := .fork 15 0 bb9_3850 bb9_4019
theorem cbb9_3849 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 1 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) bb9_3849=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3850,cbb9_4019⟩
def bb9_4214 : Cover := .fork 0 9 bb9_4215 bb9_4218
theorem cbb9_4214 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) 9 1) bb9_4214=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4215,cbb9_4218⟩
def bb9_4223 : Cover := .fork 0 9 bb9_4224 bb9_4229
theorem cbb9_4223 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) 4 3) 2 5) bb9_4223=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4224,cbb9_4229⟩
def bb9_4222 : Cover := .fork 2 5 bb9_4223 bb9_4230
theorem cbb9_4222 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) 4 3) bb9_4222=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4223,cbb9_4230⟩
def bb9_4221 : Cover := .fork 4 3 bb9_4222 bb9_4231
theorem cbb9_4221 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 9 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) bb9_4221=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4222,cbb9_4231⟩
def bb9_4213 : Cover := .fork 9 1 bb9_4214 bb9_4221
theorem cbb9_4213 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) bb9_4213=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4214,cbb9_4221⟩
def bb9_4238 : Cover := .fork 2 5 bb9_4239 bb9_4242
theorem cbb9_4238 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) 0 8) 0 7) bb9_4238=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4239,cbb9_4242⟩
def bb9_4245 : Cover := .fork 2 5 bb9_4246 bb9_4251
theorem cbb9_4245 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) 0 8) bb9_4245=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4246,cbb9_4251⟩
def bb9_4237 : Cover := .fork 0 7 bb9_4238 bb9_4245
theorem cbb9_4237 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) 0 8) bb9_4237=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4238,cbb9_4245⟩

end
end KiwiLean.S0047.BaseCert
