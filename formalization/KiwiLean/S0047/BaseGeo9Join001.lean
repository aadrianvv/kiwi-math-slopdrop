import KiwiLean.S0047.BaseGeo9Join000
import KiwiLean.S0047.BaseGeo9Part001
import KiwiLean.S0047.BaseGeo9Part002
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0188 : Cover := .fork 5 2 bb9_0189 bb9_0194
theorem cbb9_0188 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 2 8) bb9_0188=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0189,cbb9_0194⟩
def bb9_0196 : Cover := .fork 5 1 bb9_0197 bb9_0202
theorem cbb9_0196 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 4 5) 2 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 4 5) bb9_0196=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0197,cbb9_0202⟩
def bb9_0195 : Cover := .fork 4 5 bb9_0196 bb9_0203
theorem cbb9_0195 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 4 5) 2 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) bb9_0195=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0196,cbb9_0203⟩
def bb9_0187 : Cover := .fork 2 8 bb9_0188 bb9_0195
theorem cbb9_0187 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) bb9_0187=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0188,cbb9_0195⟩
def bb9_0173 : Cover := .fork 4 4 bb9_0174 bb9_0187
theorem cbb9_0173 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) bb9_0173=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0174,cbb9_0187⟩
def bb9_0153 : Cover := .fork 3 7 bb9_0154 bb9_0173
theorem cbb9_0153 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 3 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) bb9_0153=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0154,cbb9_0173⟩
def bb9_0207 : Cover := .fork 0 8 bb9_0208 bb9_0213
theorem cbb9_0207 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 1 8) 6 2) 0 9) bb9_0207=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0208,cbb9_0213⟩
def bb9_0206 : Cover := .fork 0 9 bb9_0207 bb9_0214
theorem cbb9_0206 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 1 8) 6 2) bb9_0206=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0207,cbb9_0214⟩
def bb9_0205 : Cover := .fork 6 2 bb9_0206 bb9_0215
theorem cbb9_0205 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 1 8) bb9_0205=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0206,cbb9_0215⟩
def bb9_0204 : Cover := .fork 1 8 bb9_0205 bb9_0216
theorem cbb9_0204 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) bb9_0204=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0205,cbb9_0216⟩
def bb9_0152 : Cover := .fork 6 1 bb9_0153 bb9_0204
theorem cbb9_0152 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 3 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) bb9_0152=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0153,cbb9_0204⟩
def bb9_0138 : Cover := .fork 3 6 bb9_0139 bb9_0152
theorem cbb9_0138 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) bb9_0138=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0139,cbb9_0152⟩
def bb9_0222 : Cover := .fork 5 3 bb9_0223 bb9_0224
theorem cbb9_0222 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) 1 9) 0 12) bb9_0222=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0223,cbb9_0224⟩
def bb9_0221 : Cover := .fork 0 12 bb9_0222 bb9_0229
theorem cbb9_0221 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) 1 9) bb9_0221=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0222,cbb9_0229⟩
def bb9_0219 : Cover := .fork 8 0 bb9_0220 bb9_0221
theorem cbb9_0219 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) 1 9) bb9_0219=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0220,cbb9_0221⟩
def bb9_0232 : Cover := .fork 0 12 bb9_0233 bb9_0238
theorem cbb9_0232 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 1 10) 3 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) bb9_0232=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0233,cbb9_0238⟩
def bb9_0230 : Cover := .fork 3 5 bb9_0231 bb9_0232
theorem cbb9_0230 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 1 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) bb9_0230=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0231,cbb9_0232⟩
def bb9_0218 : Cover := .fork 1 9 bb9_0219 bb9_0230
theorem cbb9_0218 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) bb9_0218=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0219,cbb9_0230⟩
def bb9_0246 : Cover := .fork 4 2 bb9_0247 bb9_0252
theorem cbb9_0246 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 3 5) bb9_0246=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0247,cbb9_0252⟩
def bb9_0244 : Cover := .fork 0 12 bb9_0245 bb9_0246
theorem cbb9_0244 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 3 5) bb9_0244=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0245,cbb9_0246⟩
def bb9_0258 : Cover := .fork 2 9 bb9_0259 bb9_0260
theorem cbb9_0258 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 6) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 4 2) bb9_0258=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0259,cbb9_0260⟩
def bb9_0256 : Cover := .fork 1 11 bb9_0257 bb9_0258
theorem cbb9_0256 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 4 2) bb9_0256=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0257,cbb9_0258⟩
def bb9_0265 : Cover := .fork 0 12 bb9_0266 bb9_0271
theorem cbb9_0265 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 6) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) bb9_0265=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0266,cbb9_0271⟩
def bb9_0255 : Cover := .fork 4 2 bb9_0256 bb9_0265
theorem cbb9_0255 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) bb9_0255=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0256,cbb9_0265⟩
def bb9_0243 : Cover := .fork 3 5 bb9_0244 bb9_0255
theorem cbb9_0243 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) bb9_0243=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0244,cbb9_0255⟩
def bb9_0278 : Cover := .fork 1 9 bb9_0279 bb9_0280
theorem cbb9_0278 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 1 10) 0 12) bb9_0278=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0279,cbb9_0280⟩
def bb9_0285 : Cover := .fork 4 2 bb9_0286 bb9_0291
theorem cbb9_0285 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 1 10) bb9_0285=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0286,cbb9_0291⟩
def bb9_0277 : Cover := .fork 0 12 bb9_0278 bb9_0285
theorem cbb9_0277 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 1 10) bb9_0277=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0278,cbb9_0285⟩
def bb9_0297 : Cover := .fork 2 9 bb9_0298 bb9_0303
theorem cbb9_0297 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 1 11) bb9_0297=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0298,cbb9_0303⟩
def bb9_0306 : Cover := .fork 3 7 bb9_0307 bb9_0310
theorem cbb9_0306 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 1 11) 1 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) bb9_0306=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0307,cbb9_0310⟩
def bb9_0296 : Cover := .fork 1 11 bb9_0297 bb9_0306
theorem cbb9_0296 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 1 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) bb9_0296=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0297,cbb9_0306⟩
def bb9_0276 : Cover := .fork 1 10 bb9_0277 bb9_0296
theorem cbb9_0276 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) bb9_0276=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0277,cbb9_0296⟩
def bb9_0242 : Cover := .fork 3 6 bb9_0243 bb9_0276
theorem cbb9_0242 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) bb9_0242=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0243,cbb9_0276⟩
def bb9_0317 : Cover := .fork 5 2 bb9_0318 bb9_0323
theorem cbb9_0317 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 4) 2 8) bb9_0317=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0318,cbb9_0323⟩
def bb9_0316 : Cover := .fork 2 8 bb9_0317 bb9_0324
theorem cbb9_0316 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 4) bb9_0316=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0317,cbb9_0324⟩
def bb9_0330 : Cover := .fork 3 6 bb9_0331 bb9_0332
theorem cbb9_0330 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 1 9) bb9_0330=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0331,cbb9_0332⟩
def bb9_0339 : Cover := .fork 5 1 bb9_0340 bb9_0345
theorem cbb9_0339 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 1 10) 2 8) bb9_0339=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0340,cbb9_0345⟩
def bb9_0338 : Cover := .fork 2 8 bb9_0339 bb9_0346
theorem cbb9_0338 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) 1 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 1 10) bb9_0338=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0339,cbb9_0346⟩
def bb9_0337 : Cover := .fork 1 10 bb9_0338 bb9_0347
theorem cbb9_0337 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) 1 10) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) bb9_0337=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0338,cbb9_0347⟩
def bb9_0329 : Cover := .fork 1 9 bb9_0330 bb9_0337
theorem cbb9_0329 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) bb9_0329=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0330,cbb9_0337⟩
def bb9_0315 : Cover := .fork 4 4 bb9_0316 bb9_0329
theorem cbb9_0315 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) bb9_0315=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0316,cbb9_0329⟩
def bb9_0241 : Cover := .fork 4 3 bb9_0242 bb9_0315
theorem cbb9_0241 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) bb9_0241=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0242,cbb9_0315⟩
def bb9_0217 : Cover := .fork 2 7 bb9_0218 bb9_0241
theorem cbb9_0217 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) bb9_0217=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0218,cbb9_0241⟩
def bb9_0137 : Cover := .fork 0 11 bb9_0138 bb9_0217
theorem cbb9_0137 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 3 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) bb9_0137=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0138,cbb9_0217⟩
def bb9_0357 : Cover := .fork 0 18 bb9_0358 bb9_0363
theorem cbb9_0357 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 6 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 2 6) 7 0) 1 8) bb9_0357=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0358,cbb9_0363⟩

end
end KiwiLean.S0047.BaseCert
