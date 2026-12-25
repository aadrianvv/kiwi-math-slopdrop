import KiwiLean.S0047.BaseGeo9Join017
import KiwiLean.S0047.BaseGeo9Part022
import KiwiLean.S0047.BaseGeo9Part023
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3186 : Cover := .fork 8 1 bb9_3187 bb9_3190
theorem cbb9_3186 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) bb9_3186=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3187,cbb9_3190⟩
def bb9_3168 : Cover := .fork 0 7 bb9_3169 bb9_3186
theorem cbb9_3168 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) bb9_3168=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3169,cbb9_3186⟩
def bb9_3166 : Cover := .fork 6 3 bb9_3167 bb9_3168
theorem cbb9_3166 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) bb9_3166=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3167,cbb9_3168⟩
def bb9_3110 : Cover := .fork 2 5 bb9_3111 bb9_3166
theorem cbb9_3110 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 6 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) bb9_3110=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3111,cbb9_3166⟩
def bb9_3207 : Cover := .fork 9 2 bb9_3208 bb9_3211
theorem cbb9_3207 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 9 2) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 14) 3 4) bb9_3207=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3208,cbb9_3211⟩
def bb9_3201 : Cover := .fork 8 2 bb9_3202 bb9_3207
theorem cbb9_3201 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 14) 3 4) bb9_3201=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3202,cbb9_3207⟩
def bb9_3197 : Cover := .fork 9 1 bb9_3198 bb9_3201
theorem cbb9_3197 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 14) 3 4) bb9_3197=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3198,cbb9_3201⟩
def bb9_3196 : Cover := .fork 3 4 bb9_3197 bb9_3214
theorem cbb9_3196 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 14) bb9_3196=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3197,cbb9_3214⟩
def bb9_3219 : Cover := .fork 8 0 bb9_3220 bb9_3223
theorem cbb9_3219 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) 2 4) 7 2) 9 0) bb9_3219=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3220,cbb9_3223⟩
def bb9_3226 : Cover := .fork 10 0 bb9_3227 bb9_3230
theorem cbb9_3226 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) 2 4) 7 2) bb9_3226=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3227,cbb9_3230⟩
def bb9_3218 : Cover := .fork 9 0 bb9_3219 bb9_3226
theorem cbb9_3218 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) 2 4) 7 2) bb9_3218=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3219,cbb9_3226⟩
def bb9_3217 : Cover := .fork 7 2 bb9_3218 bb9_3233
theorem cbb9_3217 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) 2 4) bb9_3217=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3218,cbb9_3233⟩
def bb9_3216 : Cover := .fork 2 4 bb9_3217 bb9_3236
theorem cbb9_3216 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) bb9_3216=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3217,cbb9_3236⟩
def bb9_3215 : Cover := .fork 8 1 bb9_3216 bb9_3241
theorem cbb9_3215 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) bb9_3215=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3216,cbb9_3241⟩
def bb9_3195 : Cover := .fork 0 14 bb9_3196 bb9_3215
theorem cbb9_3195 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) bb9_3195=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3196,cbb9_3215⟩
def bb9_3109 : Cover := .fork 0 11 bb9_3110 bb9_3195
theorem cbb9_3109 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 6 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) bb9_3109=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3110,cbb9_3195⟩
def bb9_3256 : Cover := .fork 0 10 bb9_3257 bb9_3260
theorem cbb9_3256 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 1 5) 0 11) bb9_3256=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3257,cbb9_3260⟩
def bb9_3250 : Cover := .fork 0 9 bb9_3251 bb9_3256
theorem cbb9_3250 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 1 5) 0 11) bb9_3250=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3251,cbb9_3256⟩
def bb9_3263 : Cover := .fork 0 13 bb9_3264 bb9_3269
theorem cbb9_3263 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 1 5) bb9_3263=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3264,cbb9_3269⟩
def bb9_3249 : Cover := .fork 0 11 bb9_3250 bb9_3263
theorem cbb9_3249 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 1 5) bb9_3249=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3250,cbb9_3263⟩
def bb9_3272 : Cover := .fork 0 8 bb9_3273 bb9_3278
theorem cbb9_3272 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 1 6) 11 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) bb9_3272=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3273,cbb9_3278⟩
def bb9_3270 : Cover := .fork 11 1 bb9_3271 bb9_3272
theorem cbb9_3270 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) bb9_3270=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3271,cbb9_3272⟩
def bb9_3248 : Cover := .fork 1 5 bb9_3249 bb9_3270
theorem cbb9_3248 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) bb9_3248=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3249,cbb9_3270⟩
def bb9_3246 : Cover := .fork 10 1 bb9_3247 bb9_3248
theorem cbb9_3246 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) bb9_3246=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3247,cbb9_3248⟩
def bb9_3292 : Cover := .fork 0 8 bb9_3293 bb9_3296
theorem cbb9_3292 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) 0 9) bb9_3292=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3293,cbb9_3296⟩
def bb9_3286 : Cover := .fork 0 7 bb9_3287 bb9_3292
theorem cbb9_3286 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) 0 9) bb9_3286=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3287,cbb9_3292⟩
def bb9_3300 : Cover := .fork 0 10 bb9_3301 bb9_3304
theorem cbb9_3300 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) 0 11) bb9_3300=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3301,cbb9_3304⟩
def bb9_3299 : Cover := .fork 0 11 bb9_3300 bb9_3309
theorem cbb9_3299 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) bb9_3299=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3300,cbb9_3309⟩
def bb9_3285 : Cover := .fork 0 9 bb9_3286 bb9_3299
theorem cbb9_3285 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) bb9_3285=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3286,cbb9_3299⟩
def bb9_3316 : Cover := .fork 2 4 bb9_3317 bb9_3318
theorem cbb9_3316 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) 7 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 11 1) 0 7) bb9_3316=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3317,cbb9_3318⟩
def bb9_3312 : Cover := .fork 7 3 bb9_3313 bb9_3316
theorem cbb9_3312 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 11 1) 0 7) bb9_3312=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3313,cbb9_3316⟩
def bb9_3323 : Cover := .fork 6 3 bb9_3324 bb9_3329
theorem cbb9_3323 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 11 1) bb9_3323=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3324,cbb9_3329⟩
def bb9_3311 : Cover := .fork 0 7 bb9_3312 bb9_3323
theorem cbb9_3311 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 11 1) bb9_3311=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3312,cbb9_3323⟩
def bb9_3330 : Cover := .fork 2 4 bb9_3331 bb9_3334
theorem cbb9_3330 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) 11 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) bb9_3330=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3331,cbb9_3334⟩
def bb9_3310 : Cover := .fork 11 1 bb9_3311 bb9_3330
theorem cbb9_3310 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) bb9_3310=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3311,cbb9_3330⟩
def bb9_3284 : Cover := .fork 10 1 bb9_3285 bb9_3310
theorem cbb9_3284 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) bb9_3284=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3285,cbb9_3310⟩
def bb9_3338 : Cover := .fork 4 4 bb9_3339 bb9_3340
theorem cbb9_3338 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 0 7) bb9_3338=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3339,cbb9_3340⟩
def bb9_3337 : Cover := .fork 0 7 bb9_3338 bb9_3345
theorem cbb9_3337 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) bb9_3337=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3338,cbb9_3345⟩
def bb9_3283 : Cover := .fork 1 5 bb9_3284 bb9_3337
theorem cbb9_3283 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) bb9_3283=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3284,cbb9_3337⟩
def bb9_3245 : Cover := .fork 5 3 bb9_3246 bb9_3283
theorem cbb9_3245 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) bb9_3245=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3246,cbb9_3283⟩
def bb9_3358 : Cover := .fork 9 2 bb9_3359 bb9_3360
theorem cbb9_3358 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) 2 4) 11 1) bb9_3358=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3359,cbb9_3360⟩
def bb9_3357 : Cover := .fork 11 1 bb9_3358 bb9_3365
theorem cbb9_3357 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) 2 4) bb9_3357=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3358,cbb9_3365⟩
def bb9_3353 : Cover := .fork 6 3 bb9_3354 bb9_3357
theorem cbb9_3353 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) 2 4) bb9_3353=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3354,cbb9_3357⟩
def bb9_3367 : Cover := .fork 10 1 bb9_3368 bb9_3371
theorem cbb9_3367 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) 11 1) bb9_3367=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3368,cbb9_3371⟩
def bb9_3366 : Cover := .fork 11 1 bb9_3367 bb9_3374
theorem cbb9_3366 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) bb9_3366=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3367,cbb9_3374⟩

end
end KiwiLean.S0047.BaseCert
