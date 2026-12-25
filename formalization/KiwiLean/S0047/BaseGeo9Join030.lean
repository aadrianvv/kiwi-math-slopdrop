import KiwiLean.S0047.BaseGeo9Join029
import KiwiLean.S0047.BaseGeo9Part037
import KiwiLean.S0047.BaseGeo9Part038
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_5305 : Cover := .fork 1 8 bb9_5306 bb9_5321
theorem cbb9_5305 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 3 3) bb9_5305=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5306,cbb9_5321⟩
def bb9_5304 : Cover := .fork 3 3 bb9_5305 bb9_5322
theorem cbb9_5304 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 2 5) (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) bb9_5304=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5305,cbb9_5322⟩
def bb9_5268 : Cover := .fork 2 4 bb9_5269 bb9_5304
theorem cbb9_5268 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) bb9_5268=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5269,cbb9_5304⟩
def bb9_5244 : Cover := .fork 11 0 bb9_5245 bb9_5268
theorem cbb9_5244 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) bb9_5244=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5245,cbb9_5268⟩
def bb9_5328 : Cover := .fork 1 7 bb9_5329 bb9_5334
theorem cbb9_5328 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 3 2) 0 11) bb9_5328=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5329,cbb9_5334⟩
def bb9_5327 : Cover := .fork 0 11 bb9_5328 bb9_5335
theorem cbb9_5327 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 14 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 3 2) bb9_5327=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5328,cbb9_5335⟩
def bb9_5325 : Cover := .fork 14 0 bb9_5326 bb9_5327
theorem cbb9_5325 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 3 2) bb9_5325=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5326,cbb9_5327⟩
def bb9_5339 : Cover := .fork 1 8 bb9_5340 bb9_5345
theorem cbb9_5339 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 11 1) 3 3) 0 11) bb9_5339=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5340,cbb9_5345⟩
def bb9_5338 : Cover := .fork 0 11 bb9_5339 bb9_5350
theorem cbb9_5338 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 11 1) 3 3) bb9_5338=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5339,cbb9_5350⟩
def bb9_5355 : Cover := .fork 2 5 bb9_5356 bb9_5361
theorem cbb9_5355 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 11 1) bb9_5355=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5356,cbb9_5361⟩
def bb9_5337 : Cover := .fork 3 3 bb9_5338 bb9_5355
theorem cbb9_5337 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 11 1) bb9_5337=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5338,cbb9_5355⟩
def bb9_5336 : Cover := .fork 11 1 bb9_5337 bb9_5362
theorem cbb9_5336 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) bb9_5336=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5337,cbb9_5362⟩
def bb9_5324 : Cover := .fork 3 2 bb9_5325 bb9_5336
theorem cbb9_5324 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) bb9_5324=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5325,cbb9_5336⟩
def bb9_5368 : Cover := .fork 5 2 bb9_5369 bb9_5372
theorem cbb9_5368 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 1 7) 2 4) 6 2) bb9_5368=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5369,cbb9_5372⟩
def bb9_5367 : Cover := .fork 6 2 bb9_5368 bb9_5377
theorem cbb9_5367 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 1 7) 2 4) bb9_5367=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5368,cbb9_5377⟩
def bb9_5366 : Cover := .fork 2 4 bb9_5367 bb9_5380
theorem cbb9_5366 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) (upperCut (upperCut (fun _=>tri 9) 0 12) 1 7) bb9_5366=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5367,cbb9_5380⟩
def bb9_5382 : Cover := .fork 1 8 bb9_5383 bb9_5388
theorem cbb9_5382 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) 1 8) (upperCut (upperCut (fun _=>tri 9) 0 12) 5 2) bb9_5382=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5383,cbb9_5388⟩
def bb9_5381 : Cover := .fork 5 2 bb9_5382 bb9_5389
theorem cbb9_5381 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) 1 8) (upperCut (fun _=>tri 9) 0 12) bb9_5381=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5382,cbb9_5389⟩
def bb9_5365 : Cover := .fork 1 7 bb9_5366 bb9_5381
theorem cbb9_5365 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) (upperCut (fun _=>tri 9) 0 12) bb9_5365=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5366,cbb9_5381⟩
def bb9_5323 : Cover := .fork 4 2 bb9_5324 bb9_5365
theorem cbb9_5323 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) (upperCut (fun _=>tri 9) 0 12) bb9_5323=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5324,cbb9_5365⟩
def bb9_5243 : Cover := .fork 10 1 bb9_5244 bb9_5323
theorem cbb9_5243 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) (upperCut (fun _=>tri 9) 0 12) bb9_5243=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5244,cbb9_5323⟩
def bb9_5027 : Cover := .fork 9 1 bb9_5028 bb9_5243
theorem cbb9_5027 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) (upperCut (fun _=>tri 9) 0 12) bb9_5027=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5028,cbb9_5243⟩
def bb9_5395 : Cover := .fork 2 3 bb9_5396 bb9_5401
theorem cbb9_5395 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 15) 1 7) bb9_5395=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5396,cbb9_5401⟩
def bb9_5394 : Cover := .fork 1 7 bb9_5395 bb9_5406
theorem cbb9_5394 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 15) bb9_5394=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5395,cbb9_5406⟩
def bb9_5413 : Cover := .fork 1 7 bb9_5414 bb9_5419
theorem cbb9_5413 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 17) 0 16) bb9_5413=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5414,cbb9_5419⟩
def bb9_5422 : Cover := .fork 1 7 bb9_5423 bb9_5426
theorem cbb9_5422 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 0 16) 0 17) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 17) bb9_5422=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5423,cbb9_5426⟩
def bb9_5412 : Cover := .fork 0 16 bb9_5413 bb9_5422
theorem cbb9_5412 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 0 16) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 17) bb9_5412=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5413,cbb9_5422⟩
def bb9_5411 : Cover := .fork 0 17 bb9_5412 bb9_5429
theorem cbb9_5411 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 0 16) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) bb9_5411=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5412,cbb9_5429⟩
def bb9_5393 : Cover := .fork 0 15 bb9_5394 bb9_5411
theorem cbb9_5393 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) bb9_5393=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5394,cbb9_5411⟩
def bb9_5437 : Cover := .fork 0 13 bb9_5438 bb9_5441
theorem cbb9_5437 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) 1 7) 3 3) bb9_5437=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5438,cbb9_5441⟩
def bb9_5444 : Cover := .fork 0 13 bb9_5445 bb9_5448
theorem cbb9_5444 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) 1 7) bb9_5444=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5445,cbb9_5448⟩
def bb9_5436 : Cover := .fork 3 3 bb9_5437 bb9_5444
theorem cbb9_5436 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) 1 7) bb9_5436=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5437,cbb9_5444⟩
def bb9_5453 : Cover := .fork 3 3 bb9_5454 bb9_5457
theorem cbb9_5453 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) bb9_5453=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5454,cbb9_5457⟩
def bb9_5435 : Cover := .fork 1 7 bb9_5436 bb9_5453
theorem cbb9_5435 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) bb9_5435=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5436,cbb9_5453⟩
def bb9_5434 : Cover := .fork 0 14 bb9_5435 bb9_5460
theorem cbb9_5434 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) bb9_5434=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5435,cbb9_5460⟩
def bb9_5392 : Cover := .fork 2 4 bb9_5393 bb9_5434
theorem cbb9_5392 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) bb9_5392=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5393,cbb9_5434⟩
def bb9_5468 : Cover := .fork 1 9 bb9_5469 bb9_5472
theorem cbb9_5468 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) 1 10) 2 4) 0 13) bb9_5468=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5469,cbb9_5472⟩
def bb9_5467 : Cover := .fork 0 13 bb9_5468 bb9_5475
theorem cbb9_5467 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) 1 10) 2 4) bb9_5467=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5468,cbb9_5475⟩
def bb9_5466 : Cover := .fork 2 4 bb9_5467 bb9_5478
theorem cbb9_5466 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) 1 10) bb9_5466=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5467,cbb9_5478⟩
def bb9_5482 : Cover := .fork 2 3 bb9_5483 bb9_5486
theorem cbb9_5482 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 1 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) 0 13) bb9_5482=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5483,cbb9_5486⟩
def bb9_5481 : Cover := .fork 0 13 bb9_5482 bb9_5491
theorem cbb9_5481 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 1 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) bb9_5481=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5482,cbb9_5491⟩
def bb9_5465 : Cover := .fork 1 10 bb9_5466 bb9_5481
theorem cbb9_5465 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) bb9_5465=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5466,cbb9_5481⟩
def bb9_5502 : Cover := .fork 9 1 bb9_5503 bb9_5508
theorem cbb9_5502 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 0 13) 3 3) bb9_5502=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5503,cbb9_5508⟩
def bb9_5498 : Cover := .fork 2 4 bb9_5499 bb9_5502
theorem cbb9_5498 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 0 13) 3 3) bb9_5498=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5499,cbb9_5502⟩
def bb9_5509 : Cover := .fork 2 5 bb9_5510 bb9_5515
theorem cbb9_5509 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 0 13) bb9_5509=true := Bool.and_eq_true_iff.mpr ⟨cbb9_5510,cbb9_5515⟩

end
end KiwiLean.S0047.BaseCert
