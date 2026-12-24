import KiwiLean.S0047.BaseGeo9Join023
import KiwiLean.S0047.BaseGeo9Part030
import KiwiLean.S0047.BaseGeo9Part031
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4255 : Cover := .fork 2 5 bb9_4256 bb9_4261
theorem cbb9_4255 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) 0 9) bb9_4255=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4256,cbb9_4261⟩
def bb9_4254 : Cover := .fork 0 9 bb9_4255 bb9_4262
theorem cbb9_4254 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) bb9_4254=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4255,cbb9_4262⟩
def bb9_4236 : Cover := .fork 0 8 bb9_4237 bb9_4254
theorem cbb9_4236 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) bb9_4236=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4237,cbb9_4254⟩
def bb9_4268 : Cover := .fork 0 8 bb9_4269 bb9_4270
theorem cbb9_4268 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 15 0) bb9_4268=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4269,cbb9_4270⟩
def bb9_4267 : Cover := .fork 15 0 bb9_4268 bb9_4275
theorem cbb9_4267 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) bb9_4267=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4268,cbb9_4275⟩
def bb9_4235 : Cover := .fork 7 2 bb9_4236 bb9_4267
theorem cbb9_4235 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) bb9_4235=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4236,cbb9_4267⟩
def bb9_4281 : Cover := .fork 2 5 bb9_4282 bb9_4287
theorem cbb9_4281 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 14 0) bb9_4281=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4282,cbb9_4287⟩
def bb9_4288 : Cover := .fork 2 4 bb9_4289 bb9_4294
theorem cbb9_4288 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 1 8) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) bb9_4288=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4289,cbb9_4294⟩
def bb9_4280 : Cover := .fork 14 0 bb9_4281 bb9_4288
theorem cbb9_4280 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) bb9_4280=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4281,cbb9_4288⟩
def bb9_4234 : Cover := .fork 1 7 bb9_4235 bb9_4280
theorem cbb9_4234 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) bb9_4234=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4235,cbb9_4280⟩
def bb9_4302 : Cover := .fork 2 3 bb9_4303 bb9_4306
theorem cbb9_4302 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 7 2) 2 4) 3 3) bb9_4302=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4303,cbb9_4306⟩
def bb9_4301 : Cover := .fork 3 3 bb9_4302 bb9_4309
theorem cbb9_4301 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 7 2) 2 4) bb9_4301=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4302,cbb9_4309⟩
def bb9_4300 : Cover := .fork 2 4 bb9_4301 bb9_4310
theorem cbb9_4300 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 7 2) bb9_4300=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4301,cbb9_4310⟩
def bb9_4311 : Cover := .fork 15 0 bb9_4312 bb9_4317
theorem cbb9_4311 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) bb9_4311=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4312,cbb9_4317⟩
def bb9_4299 : Cover := .fork 7 2 bb9_4300 bb9_4311
theorem cbb9_4299 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) bb9_4299=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4300,cbb9_4311⟩
def bb9_4295 : Cover := .fork 14 0 bb9_4296 bb9_4299
theorem cbb9_4295 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) bb9_4295=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4296,cbb9_4299⟩
def bb9_4233 : Cover := .fork 8 1 bb9_4234 bb9_4295
theorem cbb9_4233 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) bb9_4233=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4234,cbb9_4295⟩
def bb9_4321 : Cover := .fork 13 0 bb9_4322 bb9_4327
theorem cbb9_4321 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 14 0) bb9_4321=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4322,cbb9_4327⟩
def bb9_4336 : Cover := .fork 2 4 bb9_4337 bb9_4342
theorem cbb9_4336 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 0 7) 8 2) bb9_4336=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4337,cbb9_4342⟩
def bb9_4335 : Cover := .fork 8 2 bb9_4336 bb9_4343
theorem cbb9_4335 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 0 7) bb9_4335=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4336,cbb9_4343⟩
def bb9_4329 : Cover := .fork 7 2 bb9_4330 bb9_4335
theorem cbb9_4329 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 0 7) bb9_4329=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4330,cbb9_4335⟩
def bb9_4348 : Cover := .fork 7 2 bb9_4349 bb9_4350
theorem cbb9_4348 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) bb9_4348=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4349,cbb9_4350⟩
def bb9_4328 : Cover := .fork 0 7 bb9_4329 bb9_4348
theorem cbb9_4328 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) bb9_4328=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4329,cbb9_4348⟩
def bb9_4320 : Cover := .fork 14 0 bb9_4321 bb9_4328
theorem cbb9_4320 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) bb9_4320=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4321,cbb9_4328⟩
def bb9_4357 : Cover := .fork 14 0 bb9_4358 bb9_4359
theorem cbb9_4357 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 1 7) 0 9) bb9_4357=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4358,cbb9_4359⟩
def bb9_4356 : Cover := .fork 0 9 bb9_4357 bb9_4364
theorem cbb9_4356 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 1 7) bb9_4356=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4357,cbb9_4364⟩
def bb9_4355 : Cover := .fork 1 7 bb9_4356 bb9_4365
theorem cbb9_4355 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) bb9_4355=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4356,cbb9_4365⟩
def bb9_4319 : Cover := .fork 0 8 bb9_4320 bb9_4355
theorem cbb9_4319 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) bb9_4319=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4320,cbb9_4355⟩
def bb9_4367 : Cover := .fork 2 4 bb9_4368 bb9_4373
theorem cbb9_4367 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 13 0) bb9_4367=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4368,cbb9_4373⟩
def bb9_4376 : Cover := .fork 4 3 bb9_4377 bb9_4380
theorem cbb9_4376 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 0 7) 2 4) bb9_4376=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4377,cbb9_4380⟩
def bb9_4375 : Cover := .fork 2 4 bb9_4376 bb9_4385
theorem cbb9_4375 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) 13 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 0 7) bb9_4375=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4376,cbb9_4385⟩
def bb9_4388 : Cover := .fork 0 8 bb9_4389 bb9_4394
theorem cbb9_4388 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) 13 1) 0 8) (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) bb9_4388=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4389,cbb9_4394⟩
def bb9_4374 : Cover := .fork 0 7 bb9_4375 bb9_4388
theorem cbb9_4374 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) 13 1) (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) bb9_4374=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4375,cbb9_4388⟩
def bb9_4366 : Cover := .fork 13 0 bb9_4367 bb9_4374
theorem cbb9_4366 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) bb9_4366=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4367,cbb9_4374⟩
def bb9_4318 : Cover := .fork 3 3 bb9_4319 bb9_4366
theorem cbb9_4318 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) bb9_4318=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4319,cbb9_4366⟩
def bb9_4232 : Cover := .fork 9 1 bb9_4233 bb9_4318
theorem cbb9_4232 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) bb9_4232=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4233,cbb9_4318⟩
def bb9_4212 : Cover := .fork 12 0 bb9_4213 bb9_4232
theorem cbb9_4212 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) bb9_4212=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4213,cbb9_4232⟩
def bb9_3848 : Cover := .fork 6 2 bb9_3849 bb9_4212
theorem cbb9_3848 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 1 7) (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) bb9_3848=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3849,cbb9_4212⟩
def bb9_4407 : Cover := .fork 3 5 bb9_4408 bb9_4411
theorem cbb9_4407 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) 4 2) bb9_4407=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4408,cbb9_4411⟩
def bb9_4403 : Cover := .fork 8 1 bb9_4404 bb9_4407
theorem cbb9_4403 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) 4 2) bb9_4403=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4404,cbb9_4407⟩
def bb9_4415 : Cover := .fork 8 1 bb9_4416 bb9_4419
theorem cbb9_4415 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) 3 5) bb9_4415=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4416,cbb9_4419⟩
def bb9_4414 : Cover := .fork 3 5 bb9_4415 bb9_4422
theorem cbb9_4414 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) bb9_4414=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4415,cbb9_4422⟩
def bb9_4402 : Cover := .fork 4 2 bb9_4403 bb9_4414
theorem cbb9_4402 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) bb9_4402=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4403,cbb9_4414⟩
def bb9_4428 : Cover := .fork 8 1 bb9_4429 bb9_4432
theorem cbb9_4428 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 2 6) bb9_4428=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4429,cbb9_4432⟩
def bb9_4427 : Cover := .fork 2 6 bb9_4428 bb9_4435
theorem cbb9_4427 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) bb9_4427=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4428,cbb9_4435⟩

end
end KiwiLean.S0047.BaseCert
