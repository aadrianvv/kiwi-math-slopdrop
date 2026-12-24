import KiwiLean.S0047.BaseGeo8Part001
import KiwiLean.S0047.BaseGeo8Part002
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0194 : Cover := .fork 1 7 bb8_0195 bb8_0196
theorem cbb8_0194 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) 0 11) bb8_0194=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0195,cbb8_0196⟩
def bb8_0192 : Cover := .fork 9 0 bb8_0193 bb8_0194
theorem cbb8_0192 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) 0 11) bb8_0192=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0193,cbb8_0194⟩
def bb8_0202 : Cover := .fork 6 1 bb8_0203 bb8_0208
theorem cbb8_0202 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) 0 12) bb8_0202=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0203,cbb8_0208⟩
def bb8_0209 : Cover := .fork 8 0 bb8_0210 bb8_0211
theorem cbb8_0209 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) bb8_0209=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0210,cbb8_0211⟩
def bb8_0201 : Cover := .fork 0 12 bb8_0202 bb8_0209
theorem cbb8_0201 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) bb8_0201=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0202,cbb8_0209⟩
def bb8_0191 : Cover := .fork 0 11 bb8_0192 bb8_0201
theorem cbb8_0191 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) bb8_0191=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0192,cbb8_0201⟩
def bb8_0216 : Cover := .fork 7 0 bb8_0217 bb8_0218
theorem cbb8_0216 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) bb8_0216=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0217,cbb8_0218⟩
def bb8_0190 : Cover := .fork 0 13 bb8_0191 bb8_0216
theorem cbb8_0190 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) bb8_0190=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0191,cbb8_0216⟩
def bb8_0227 : Cover := .fork 3 4 bb8_0228 bb8_0233
theorem cbb8_0227 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) 1 7) bb8_0227=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0228,cbb8_0233⟩
def bb8_0225 : Cover := .fork 9 0 bb8_0226 bb8_0227
theorem cbb8_0225 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) 1 7) bb8_0225=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0226,cbb8_0227⟩
def bb8_0238 : Cover := .fork 1 8 bb8_0239 bb8_0240
theorem cbb8_0238 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 1 8) 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) bb8_0238=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0239,cbb8_0240⟩
def bb8_0236 : Cover := .fork 3 4 bb8_0237 bb8_0238
theorem cbb8_0236 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) bb8_0236=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0237,cbb8_0238⟩
def bb8_0224 : Cover := .fork 1 7 bb8_0225 bb8_0236
theorem cbb8_0224 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) bb8_0224=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0225,cbb8_0236⟩
def bb8_0246 : Cover := .fork 0 12 bb8_0247 bb8_0252
theorem cbb8_0246 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 13) bb8_0246=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0247,cbb8_0252⟩
def bb8_0245 : Cover := .fork 0 13 bb8_0246 bb8_0255
theorem cbb8_0245 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) bb8_0245=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0246,cbb8_0255⟩
def bb8_0223 : Cover := .fork 0 11 bb8_0224 bb8_0245
theorem cbb8_0223 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) bb8_0223=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0224,cbb8_0245⟩
def bb8_0189 : Cover := .fork 2 4 bb8_0190 bb8_0223
theorem cbb8_0189 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 4 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) bb8_0189=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0190,cbb8_0223⟩
def bb8_0266 : Cover := .fork 4 5 bb8_0267 bb8_0268
theorem cbb8_0266 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 3 6) 4 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 9) bb8_0266=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0267,cbb8_0268⟩
def bb8_0264 : Cover := .fork 4 4 bb8_0265 bb8_0266
theorem cbb8_0264 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 3 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 9) bb8_0264=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0265,cbb8_0266⟩
def bb8_0260 : Cover := .fork 3 5 bb8_0261 bb8_0264
theorem cbb8_0260 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 9) bb8_0260=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0261,cbb8_0264⟩
def bb8_0277 : Cover := .fork 0 10 bb8_0278 bb8_0281
theorem cbb8_0277 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 0 10) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 11) 5 1) bb8_0277=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0278,cbb8_0281⟩
def bb8_0276 : Cover := .fork 5 1 bb8_0277 bb8_0284
theorem cbb8_0276 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 0 10) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 11) bb8_0276=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0277,cbb8_0284⟩
def bb8_0274 : Cover := .fork 4 3 bb8_0275 bb8_0276
theorem cbb8_0274 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 11) bb8_0274=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0275,cbb8_0276⟩
def bb8_0273 : Cover := .fork 0 11 bb8_0274 bb8_0285
theorem cbb8_0273 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) bb8_0273=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0274,cbb8_0285⟩
def bb8_0259 : Cover := .fork 0 9 bb8_0260 bb8_0273
theorem cbb8_0259 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) bb8_0259=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0260,cbb8_0273⟩
def bb8_0290 : Cover := .fork 1 8 bb8_0291 bb8_0292
theorem cbb8_0290 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 3 4) 0 10) bb8_0290=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0291,cbb8_0292⟩
def bb8_0289 : Cover := .fork 0 10 bb8_0290 bb8_0297
theorem cbb8_0289 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 3 4) bb8_0289=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0290,cbb8_0297⟩
def bb8_0306 : Cover := .fork 3 5 bb8_0307 bb8_0312
theorem cbb8_0306 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) 3 5) 4 4) (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) bb8_0306=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0307,cbb8_0312⟩
def bb8_0302 : Cover := .fork 4 3 bb8_0303 bb8_0306
theorem cbb8_0302 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) 3 5) (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) bb8_0302=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0303,cbb8_0306⟩
def bb8_0288 : Cover := .fork 3 4 bb8_0289 bb8_0302
theorem cbb8_0288 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) bb8_0288=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0289,cbb8_0302⟩
def bb8_0258 : Cover := .fork 1 7 bb8_0259 bb8_0288
theorem cbb8_0258 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 2 6) (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) bb8_0258=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0259,cbb8_0288⟩
def bb8_0188 : Cover := .fork 2 5 bb8_0189 bb8_0258
theorem cbb8_0188 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 4 3) (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) bb8_0188=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0189,cbb8_0258⟩
def bb8_0314 : Cover := .fork 1 6 bb8_0315 bb8_0320
theorem cbb8_0314 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 5 3) (upperCut (upperCut (fun _=>tri 8) 10 0) 4 3) bb8_0314=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0315,cbb8_0320⟩
def bb8_0332 : Cover := .fork 8 2 bb8_0333 bb8_0334
theorem cbb8_0332 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) 3 4) 2 4) 0 5) bb8_0332=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0333,cbb8_0334⟩
def bb8_0331 : Cover := .fork 0 5 bb8_0332 bb8_0339
theorem cbb8_0331 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) 3 4) 2 4) bb8_0331=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0332,cbb8_0339⟩
def bb8_0330 : Cover := .fork 2 4 bb8_0331 bb8_0340
theorem cbb8_0330 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) 3 4) bb8_0330=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0331,cbb8_0340⟩
def bb8_0342 : Cover := .fork 0 5 bb8_0343 bb8_0348
theorem cbb8_0342 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) 1 5) bb8_0342=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0343,cbb8_0348⟩
def bb8_0341 : Cover := .fork 1 5 bb8_0342 bb8_0349
theorem cbb8_0341 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 3 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) bb8_0341=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0342,cbb8_0349⟩
def bb8_0329 : Cover := .fork 3 4 bb8_0330 bb8_0341
theorem cbb8_0329 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) bb8_0329=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0330,cbb8_0341⟩
def bb8_0352 : Cover := .fork 6 2 bb8_0353 bb8_0354
theorem cbb8_0352 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 7) (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) bb8_0352=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0353,cbb8_0354⟩
def bb8_0328 : Cover := .fork 0 6 bb8_0329 bb8_0352
theorem cbb8_0328 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) bb8_0328=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0329,cbb8_0352⟩
def bb8_0362 : Cover := .fork 6 0 bb8_0363 bb8_0366
theorem cbb8_0362 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 6 1) 1 6) 7 0) bb8_0362=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0363,cbb8_0366⟩
def bb8_0361 : Cover := .fork 7 0 bb8_0362 bb8_0369
theorem cbb8_0361 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 8) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 6 1) 1 6) bb8_0361=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0362,cbb8_0369⟩
def bb8_0360 : Cover := .fork 1 6 bb8_0361 bb8_0372
theorem cbb8_0360 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 8) (upperCut (upperCut (fun _=>tri 8) 10 0) 6 1) bb8_0360=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0361,cbb8_0372⟩
def bb8_0359 : Cover := .fork 6 1 bb8_0360 bb8_0373
theorem cbb8_0359 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 8) (upperCut (fun _=>tri 8) 10 0) bb8_0359=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0360,cbb8_0373⟩

end
end KiwiLean.S0047.BaseCert
