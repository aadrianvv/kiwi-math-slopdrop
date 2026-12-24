import KiwiLean.S0047.BaseGeo9Join028
import KiwiLean.S0047.BaseGeo9Part036
import KiwiLean.S0047.BaseGeo9Part037
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_5127 : Cover := .fork 3 4 bb9_5128 bb9_5131
theorem cbb9_5127 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 0 12) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 2 5) 6 2) bb9_5127=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5128,cbb9_5131⟩
def bb9_5121 : Cover := .fork 2 4 bb9_5122 bb9_5127
theorem cbb9_5121 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 2 5) 6 2) bb9_5121=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5122,cbb9_5127⟩
def bb9_5120 : Cover := .fork 6 2 bb9_5121 bb9_5134
theorem cbb9_5120 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 2 5) bb9_5120=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5121,cbb9_5134⟩
def bb9_5119 : Cover := .fork 2 5 bb9_5120 bb9_5139
theorem cbb9_5119 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) bb9_5119=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5120,cbb9_5139⟩
def bb9_5089 : Cover := .fork 0 11 bb9_5090 bb9_5119
theorem cbb9_5089 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) bb9_5089=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5090,cbb9_5119⟩
def bb9_5029 : Cover := .fork 1 7 bb9_5030 bb9_5089
theorem cbb9_5029 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) bb9_5029=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5030,cbb9_5089⟩
def bb9_5149 : Cover := .fork 5 2 bb9_5150 bb9_5153
theorem cbb9_5149 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) 2 4) 3 3) 2 3) bb9_5149=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5150,cbb9_5153⟩
def bb9_5148 : Cover := .fork 2 3 bb9_5149 bb9_5156
theorem cbb9_5148 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) 2 4) 3 3) bb9_5148=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5149,cbb9_5156⟩
def bb9_5147 : Cover := .fork 3 3 bb9_5148 bb9_5161
theorem cbb9_5147 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) 2 4) bb9_5147=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5148,cbb9_5161⟩
def bb9_5170 : Cover := .fork 1 10 bb9_5171 bb9_5176
theorem cbb9_5170 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 5) 10 1) 1 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) bb9_5170=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5171,cbb9_5176⟩
def bb9_5166 : Cover := .fork 1 9 bb9_5167 bb9_5170
theorem cbb9_5166 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 5) 10 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) bb9_5166=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5167,cbb9_5170⟩
def bb9_5164 : Cover := .fork 10 0 bb9_5165 bb9_5166
theorem cbb9_5164 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) bb9_5164=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5165,cbb9_5166⟩
def bb9_5146 : Cover := .fork 2 4 bb9_5147 bb9_5164
theorem cbb9_5146 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) bb9_5146=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5147,cbb9_5164⟩
def bb9_5180 : Cover := .fork 5 2 bb9_5181 bb9_5184
theorem cbb9_5180 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) 1 10) 1 9) bb9_5180=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5181,cbb9_5184⟩
def bb9_5187 : Cover := .fork 5 2 bb9_5188 bb9_5191
theorem cbb9_5187 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) 1 10) bb9_5187=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5188,cbb9_5191⟩
def bb9_5179 : Cover := .fork 1 9 bb9_5180 bb9_5187
theorem cbb9_5179 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) 1 10) bb9_5179=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5180,cbb9_5187⟩
def bb9_5195 : Cover := .fork 1 11 bb9_5196 bb9_5199
theorem cbb9_5195 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) 5 2) bb9_5195=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5196,cbb9_5199⟩
def bb9_5194 : Cover := .fork 5 2 bb9_5195 bb9_5202
theorem cbb9_5194 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 1 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) bb9_5194=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5195,cbb9_5202⟩
def bb9_5178 : Cover := .fork 1 10 bb9_5179 bb9_5194
theorem cbb9_5178 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) bb9_5178=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5179,cbb9_5194⟩
def bb9_5203 : Cover := .fork 4 3 bb9_5204 bb9_5209
theorem cbb9_5203 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) bb9_5203=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5204,cbb9_5209⟩
def bb9_5177 : Cover := .fork 3 3 bb9_5178 bb9_5203
theorem cbb9_5177 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) bb9_5177=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5178,cbb9_5203⟩
def bb9_5145 : Cover := .fork 0 11 bb9_5146 bb9_5177
theorem cbb9_5145 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) bb9_5145=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5146,cbb9_5177⟩
def bb9_5214 : Cover := .fork 2 7 bb9_5215 bb9_5218
theorem cbb9_5214 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 9) 5 2) 3 4) 0 11) bb9_5214=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5215,cbb9_5218⟩
def bb9_5213 : Cover := .fork 0 11 bb9_5214 bb9_5221
theorem cbb9_5213 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 9) 5 2) 3 4) bb9_5213=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5214,cbb9_5221⟩
def bb9_5212 : Cover := .fork 3 4 bb9_5213 bb9_5226
theorem cbb9_5212 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 9) 5 2) bb9_5212=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5213,cbb9_5226⟩
def bb9_5211 : Cover := .fork 5 2 bb9_5212 bb9_5227
theorem cbb9_5211 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 9) bb9_5211=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5212,cbb9_5227⟩
def bb9_5235 : Cover := .fork 1 10 bb9_5236 bb9_5241
theorem cbb9_5235 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 1 10) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 3 3) bb9_5235=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5236,cbb9_5241⟩
def bb9_5229 : Cover := .fork 0 11 bb9_5230 bb9_5235
theorem cbb9_5229 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 1 10) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 3 3) bb9_5229=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5230,cbb9_5235⟩
def bb9_5228 : Cover := .fork 3 3 bb9_5229 bb9_5242
theorem cbb9_5228 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 1 10) (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) bb9_5228=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5229,cbb9_5242⟩
def bb9_5210 : Cover := .fork 1 9 bb9_5211 bb9_5228
theorem cbb9_5210 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) bb9_5210=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5211,cbb9_5228⟩
def bb9_5144 : Cover := .fork 2 5 bb9_5145 bb9_5210
theorem cbb9_5144 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) bb9_5144=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5145,cbb9_5210⟩
def bb9_5028 : Cover := .fork 1 8 bb9_5029 bb9_5144
theorem cbb9_5028 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) bb9_5028=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5029,cbb9_5144⟩
def bb9_5253 : Cover := .fork 4 3 bb9_5254 bb9_5259
theorem cbb9_5253 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 11 0) 1 8) 1 7) bb9_5253=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5254,cbb9_5259⟩
def bb9_5247 : Cover := .fork 3 4 bb9_5248 bb9_5253
theorem cbb9_5247 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 11 0) 1 8) 1 7) bb9_5247=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5248,cbb9_5253⟩
def bb9_5246 : Cover := .fork 1 7 bb9_5247 bb9_5260
theorem cbb9_5246 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 11 0) 1 8) bb9_5246=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5247,cbb9_5260⟩
def bb9_5245 : Cover := .fork 1 8 bb9_5246 bb9_5265
theorem cbb9_5245 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 11 0) bb9_5245=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5246,cbb9_5265⟩
def bb9_5271 : Cover := .fork 0 11 bb9_5272 bb9_5277
theorem cbb9_5271 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 1 8) 14 0) bb9_5271=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5272,cbb9_5277⟩
def bb9_5270 : Cover := .fork 14 0 bb9_5271 bb9_5280
theorem cbb9_5270 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 1 8) bb9_5270=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5271,cbb9_5280⟩
def bb9_5290 : Cover := .fork 1 9 bb9_5291 bb9_5296
theorem cbb9_5290 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 1 9) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 0 11) bb9_5290=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5291,cbb9_5296⟩
def bb9_5286 : Cover := .fork 2 3 bb9_5287 bb9_5290
theorem cbb9_5286 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 0 11) bb9_5286=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5287,cbb9_5290⟩
def bb9_5297 : Cover := .fork 2 3 bb9_5298 bb9_5303
theorem cbb9_5297 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 1 9) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) bb9_5297=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5298,cbb9_5303⟩
def bb9_5285 : Cover := .fork 0 11 bb9_5286 bb9_5297
theorem cbb9_5285 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) bb9_5285=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5286,cbb9_5297⟩
def bb9_5269 : Cover := .fork 1 8 bb9_5270 bb9_5285
theorem cbb9_5269 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) bb9_5269=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5270,cbb9_5285⟩
def bb9_5307 : Cover := .fork 0 11 bb9_5308 bb9_5311
theorem cbb9_5307 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 3 3) 1 8) 1 7) bb9_5307=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5308,cbb9_5311⟩
def bb9_5306 : Cover := .fork 1 7 bb9_5307 bb9_5316
theorem cbb9_5306 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 3 3) 1 8) bb9_5306=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5307,cbb9_5316⟩

end
end KiwiLean.S0047.BaseCert
