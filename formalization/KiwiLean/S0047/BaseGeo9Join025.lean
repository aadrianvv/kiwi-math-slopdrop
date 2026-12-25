import KiwiLean.S0047.BaseGeo9Join024
import KiwiLean.S0047.BaseGeo9Part031
import KiwiLean.S0047.BaseGeo9Part032
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4401 : Cover := .fork 4 3 bb9_4402 bb9_4427
theorem cbb9_4401 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) bb9_4401=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4402,cbb9_4427⟩
def bb9_4436 : Cover := .fork 0 7 bb9_4437 bb9_4440
theorem cbb9_4436 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) bb9_4436=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4437,cbb9_4440⟩
def bb9_4400 : Cover := .fork 9 1 bb9_4401 bb9_4436
theorem cbb9_4400 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) bb9_4400=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4401,cbb9_4436⟩
def bb9_4447 : Cover := .fork 14 0 bb9_4448 bb9_4453
theorem cbb9_4447 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 2) 0 9) bb9_4447=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4448,cbb9_4453⟩
def bb9_4454 : Cover := .fork 1 7 bb9_4455 bb9_4460
theorem cbb9_4454 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 2) bb9_4454=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4455,cbb9_4460⟩
def bb9_4446 : Cover := .fork 0 9 bb9_4447 bb9_4454
theorem cbb9_4446 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 2) bb9_4446=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4447,cbb9_4454⟩
def bb9_4463 : Cover := .fork 9 1 bb9_4464 bb9_4469
theorem cbb9_4463 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 3) 1 7) bb9_4463=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4464,cbb9_4469⟩
def bb9_4462 : Cover := .fork 1 7 bb9_4463 bb9_4470
theorem cbb9_4462 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 3) bb9_4462=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4463,cbb9_4470⟩
def bb9_4461 : Cover := .fork 4 3 bb9_4462 bb9_4471
theorem cbb9_4461 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) bb9_4461=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4462,cbb9_4471⟩
def bb9_4445 : Cover := .fork 4 2 bb9_4446 bb9_4461
theorem cbb9_4445 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) bb9_4445=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4446,cbb9_4461⟩
def bb9_4399 : Cover := .fork 0 8 bb9_4400 bb9_4445
theorem cbb9_4399 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) bb9_4399=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4400,cbb9_4445⟩
def bb9_4397 : Cover := .fork 12 0 bb9_4398 bb9_4399
theorem cbb9_4397 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) bb9_4397=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4398,cbb9_4399⟩
def bb9_4477 : Cover := .fork 4 4 bb9_4478 bb9_4481
theorem cbb9_4477 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 0 8) 0 7) bb9_4477=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4478,cbb9_4481⟩
def bb9_4484 : Cover := .fork 4 4 bb9_4485 bb9_4488
theorem cbb9_4484 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 0 8) bb9_4484=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4485,cbb9_4488⟩
def bb9_4476 : Cover := .fork 0 7 bb9_4477 bb9_4484
theorem cbb9_4476 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 0 8) bb9_4476=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4477,cbb9_4484⟩
def bb9_4492 : Cover := .fork 4 4 bb9_4493 bb9_4496
theorem cbb9_4492 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 0 9) bb9_4492=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4493,cbb9_4496⟩
def bb9_4499 : Cover := .fork 4 4 bb9_4500 bb9_4503
theorem cbb9_4499 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) bb9_4499=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4500,cbb9_4503⟩
def bb9_4491 : Cover := .fork 0 9 bb9_4492 bb9_4499
theorem cbb9_4491 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) bb9_4491=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4492,cbb9_4499⟩
def bb9_4475 : Cover := .fork 0 8 bb9_4476 bb9_4491
theorem cbb9_4475 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) bb9_4475=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4476,cbb9_4491⟩
def bb9_4474 : Cover := .fork 9 1 bb9_4475 bb9_4506
theorem cbb9_4474 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) bb9_4474=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4475,cbb9_4506⟩
def bb9_4511 : Cover := .fork 2 5 bb9_4512 bb9_4517
theorem cbb9_4511 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 1 8) 11 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) bb9_4511=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4512,cbb9_4517⟩
def bb9_4509 : Cover := .fork 11 0 bb9_4510 bb9_4511
theorem cbb9_4509 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) bb9_4509=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4510,cbb9_4511⟩
def bb9_4473 : Cover := .fork 1 7 bb9_4474 bb9_4509
theorem cbb9_4473 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) bb9_4473=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4474,cbb9_4509⟩
def bb9_4526 : Cover := .fork 0 8 bb9_4527 bb9_4530
theorem cbb9_4526 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 4 4) 1 7) bb9_4526=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4527,cbb9_4530⟩
def bb9_4525 : Cover := .fork 1 7 bb9_4526 bb9_4535
theorem cbb9_4525 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 4 4) bb9_4525=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4526,cbb9_4535⟩
def bb9_4519 : Cover := .fork 8 1 bb9_4520 bb9_4525
theorem cbb9_4519 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 4 4) bb9_4519=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4520,cbb9_4525⟩
def bb9_4540 : Cover := .fork 0 8 bb9_4541 bb9_4544
theorem cbb9_4540 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) 4 5) (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) bb9_4540=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4541,cbb9_4544⟩
def bb9_4518 : Cover := .fork 4 4 bb9_4519 bb9_4540
theorem cbb9_4518 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) bb9_4518=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4519,cbb9_4540⟩
def bb9_4472 : Cover := .fork 3 5 bb9_4473 bb9_4518
theorem cbb9_4472 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) bb9_4472=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4473,cbb9_4518⟩
def bb9_4396 : Cover := .fork 5 2 bb9_4397 bb9_4472
theorem cbb9_4396 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) bb9_4396=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4397,cbb9_4472⟩
def bb9_4556 : Cover := .fork 2 5 bb9_4557 bb9_4560
theorem cbb9_4556 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) 0 7) 3 5) bb9_4556=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4557,cbb9_4560⟩
def bb9_4563 : Cover := .fork 4 5 bb9_4564 bb9_4567
theorem cbb9_4563 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) 0 7) bb9_4563=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4564,cbb9_4567⟩
def bb9_4555 : Cover := .fork 3 5 bb9_4556 bb9_4563
theorem cbb9_4555 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) 0 7) bb9_4555=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4556,cbb9_4563⟩
def bb9_4571 : Cover := .fork 2 5 bb9_4572 bb9_4575
theorem cbb9_4571 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) 3 5) bb9_4571=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4572,cbb9_4575⟩
def bb9_4570 : Cover := .fork 3 5 bb9_4571 bb9_4578
theorem cbb9_4570 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) bb9_4570=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4571,cbb9_4578⟩
def bb9_4554 : Cover := .fork 0 7 bb9_4555 bb9_4570
theorem cbb9_4554 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) bb9_4554=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4555,cbb9_4570⟩
def bb9_4583 : Cover := .fork 0 9 bb9_4584 bb9_4587
theorem cbb9_4583 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) bb9_4583=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4584,cbb9_4587⟩
def bb9_4553 : Cover := .fork 0 8 bb9_4554 bb9_4583
theorem cbb9_4553 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) bb9_4553=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4554,cbb9_4583⟩
def bb9_4592 : Cover := .fork 2 5 bb9_4593 bb9_4598
theorem cbb9_4592 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 1 8) 10 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) bb9_4592=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4593,cbb9_4598⟩
def bb9_4590 : Cover := .fork 10 0 bb9_4591 bb9_4592
theorem cbb9_4590 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) bb9_4590=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4591,cbb9_4592⟩
def bb9_4552 : Cover := .fork 1 7 bb9_4553 bb9_4590
theorem cbb9_4552 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) bb9_4552=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4553,cbb9_4590⟩
def bb9_4606 : Cover := .fork 0 8 bb9_4607 bb9_4612
theorem cbb9_4606 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 2 7) 9 1) 3 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 4 4) bb9_4606=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4607,cbb9_4612⟩
def bb9_4602 : Cover := .fork 3 5 bb9_4603 bb9_4606
theorem cbb9_4602 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 2 7) 9 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 4 4) bb9_4602=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4603,cbb9_4606⟩
def bb9_4600 : Cover := .fork 9 0 bb9_4601 bb9_4602
theorem cbb9_4600 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 2 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 4 4) bb9_4600=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4601,cbb9_4602⟩
def bb9_4599 : Cover := .fork 4 4 bb9_4600 bb9_4613
theorem cbb9_4599 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 2 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) bb9_4599=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4600,cbb9_4613⟩

end
end KiwiLean.S0047.BaseCert
