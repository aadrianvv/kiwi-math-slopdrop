import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4377 : Cover := (.fork 11 1 (.four [4,3,3,3,3,3,2,1,1,1,1,1,1,1]) (.four [4,3,3,3,3,2,2,2,2,2,1,1]))
theorem cbb9_4377 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 0 7) 2 4) 4 3) bb9_4377=true := by decide +kernel
def bb9_4380 : Cover := (.fork 5 3 (.fork 7 2 (.four [6,3,3,2,2,2,2,2,2,1,1,1,1]) (.four [5,3,3,3,3,3,2,2,1,1,1,1])) (.four [4,4,4,3,3,2,2,2,1,1,1,1]))
theorem cbb9_4380 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) 13 1) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 0 7) 2 4) bb9_4380=true := by decide +kernel
def bb9_4385 : Cover := (.fork 4 3 (.four [3,3,3,3,3,3,2,2,2,1,1,1,1]) (.four [4,4,4,3,3,2,2,2,1,1,1,1]))
theorem cbb9_4385 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) 13 1) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 0 7) bb9_4385=true := by decide +kernel
def bb9_4389 : Cover := (.fork 2 4 (.fork 4 3 (.four [3,3,3,3,3,3,2,2,2,1,1,1,1]) (.four [4,4,4,3,3,2,2,2,1,1,1,1])) (.four [5,4,3,3,3,2,2,2,1,1,1,1]))
theorem cbb9_4389 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) 13 1) 0 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 0 8) bb9_4389=true := by decide +kernel
def bb9_4394 : Cover := (.four [5,4,3,3,3,2,2,2,1,1,1,1])
theorem cbb9_4394 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) 13 1) 0 8) 0 9) (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) bb9_4394=true := by decide +kernel
def bb9_4398 : Cover := (.four [7,7,4,2,2,2,2,2])
theorem cbb9_4398 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 12 0) bb9_4398=true := by decide +kernel
def bb9_4404 : Cover := (.fork 17 0 (.four [7,7,3,2,1,1,1,1,1,1,1,1,1]) (.four [7,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4404 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) 4 2) 8 1) bb9_4404=true := by decide +kernel
def bb9_4408 : Cover := (.fork 1 7 (.four [7,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,5,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4408 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) 4 2) 3 5) bb9_4408=true := by decide +kernel
def bb9_4411 : Cover := (.fork 1 7 (.four [7,6,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [8,7,2,2,2,1,1,1,1,1,1,1]))
theorem cbb9_4411 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 8 2) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) 4 2) bb9_4411=true := by decide +kernel
def bb9_4416 : Cover := (.fork 1 7 (.four [7,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,6,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4416 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) 3 5) 8 1) bb9_4416=true := by decide +kernel
def bb9_4419 : Cover := (.fork 1 7 (.four [7,5,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [8,6,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4419 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 4 3) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) 3 5) bb9_4419=true := by decide +kernel
def bb9_4422 : Cover := (.fork 8 1 (.fork 1 7 (.four [7,7,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [8,8,2,2,1,1,1,1,1,1,1,1])) (.four [7,7,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4422 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 4 3) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 4 3) bb9_4422=true := by decide +kernel
def bb9_4429 : Cover := (.fork 3 5 (.four [7,6,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,7,3,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4429 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 2 6) 8 1) bb9_4429=true := by decide +kernel
def bb9_4432 : Cover := (.fork 4 4 (.four [7,6,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [7,7,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4432 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 4 4) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) 2 6) bb9_4432=true := by decide +kernel
def bb9_4435 : Cover := (.four [7,7,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_4435 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 4 4) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 9 1) bb9_4435=true := by decide +kernel
def bb9_4437 : Cover := (.fork 14 0 (.four [7,5,2,2,2,2,2,2,2,2]) (.four [5,2,2,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb9_4437 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) 0 7) bb9_4437=true := by decide +kernel
def bb9_4440 : Cover := (.fork 1 7 (.fork 14 0 (.four [8,4,2,2,2,2,2,2,2,2]) (.four [7,2,2,2,2,2,2,2,2,1,1,1,1,1])) (.four [8,2,2,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_4440 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 9 2) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 0 8) bb9_4440=true := by decide +kernel
def bb9_4448 : Cover := (.fork 3 5 (.fork 2 6 (.four [9,4,2,2,2,2,2,2,2,1]) (.four [9,5,2,2,2,2,2,2,1,1])) (.four [9,5,2,2,2,2,2,2,1,1]))
theorem cbb9_4448 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 2) 0 9) 14 0) bb9_4448=true := by decide +kernel
def bb9_4453 : Cover := (.four [7,2,2,2,2,2,2,2,1,1,1,1,1,1,1])
theorem cbb9_4453 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 2) 0 9) bb9_4453=true := by decide +kernel
def bb9_4455 : Cover := (.fork 9 1 (.fork 2 6 (.four [10,3,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [10,5,2,2,2,1,1,1,1,1,1,1])) (.four [9,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_4455 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 2) 1 7) bb9_4455=true := by decide +kernel
def bb9_4460 : Cover := (.four [9,2,2,2,2,2,2,2,1,1,1,1,1])
theorem cbb9_4460 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 0 10) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 2) bb9_4460=true := by decide +kernel
def bb9_4464 : Cover := (.fork 0 9 (.fork 2 6 (.four [9,4,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [9,6,2,2,2,1,1,1,1,1,1,1])) (.four [10,4,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4464 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 3) 1 7) 9 1) bb9_4464=true := by decide +kernel
def bb9_4469 : Cover := (.four [9,2,2,2,2,2,2,2,2,1,1,1])
theorem cbb9_4469 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 4 3) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 3) 1 7) bb9_4469=true := by decide +kernel
def bb9_4470 : Cover := (.four [9,2,2,2,2,2,2,2,1,1,1,1,1])
theorem cbb9_4470 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 4 3) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) 4 3) bb9_4470=true := by decide +kernel
def bb9_4471 : Cover := (.four [9,2,2,2,2,2,2,2,1,1,1,1,1])
theorem cbb9_4471 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 12 1) 0 9) 4 3) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 5 2) bb9_4471=true := by decide +kernel
def bb9_4478 : Cover := (.fork 8 1 (.four [7,6,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,6,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4478 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 0 8) 0 7) 4 4) bb9_4478=true := by decide +kernel
def bb9_4481 : Cover := (.fork 8 1 (.four [7,7,3,2,1,1,1,1,1,1,1,1,1]) (.four [7,7,3,2,2,1,1,1,1,1,1,1]))
theorem cbb9_4481 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 0 8) 0 7) bb9_4481=true := by decide +kernel
def bb9_4485 : Cover := (.fork 8 1 (.four [8,6,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [8,6,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4485 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 0 8) 4 4) bb9_4485=true := by decide +kernel
def bb9_4488 : Cover := (.fork 8 1 (.four [8,7,3,2,1,1,1,1,1,1,1,1]) (.four [8,7,3,2,2,1,1,1,1,1,1]))
theorem cbb9_4488 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 0 8) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 0 8) bb9_4488=true := by decide +kernel
def bb9_4493 : Cover := (.fork 8 1 (.four [9,6,2,2,1,1,1,1,1,1,1,1,1]) (.four [9,6,2,2,2,1,1,1,1,1,1,1]))
theorem cbb9_4493 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 0 9) 4 4) bb9_4493=true := by decide +kernel
def bb9_4496 : Cover := (.fork 8 1 (.four [9,7,3,2,1,1,1,1,1,1,1]) (.four [9,7,3,2,2,1,1,1,1,1]))
theorem cbb9_4496 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 0 9) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 0 9) bb9_4496=true := by decide +kernel
def bb9_4500 : Cover := (.fork 8 1 (.four [10,6,2,2,1,1,1,1,1,1,1,1]) (.four [10,6,2,2,2,1,1,1,1,1,1]))
theorem cbb9_4500 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) 4 4) bb9_4500=true := by decide +kernel
def bb9_4503 : Cover := (.fork 8 1 (.four [10,7,3,2,1,1,1,1,1,1]) (.four [10,7,3,2,2,1,1,1,1]))
theorem cbb9_4503 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 0 9) 0 10) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) 9 1) bb9_4503=true := by decide +kernel
def bb9_4506 : Cover := (.fork 12 0 (.four [7,7,4,2,2,2,2,2]) (.four [5,5,2,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_4506 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 1 7) bb9_4506=true := by decide +kernel
def bb9_4510 : Cover := (.four [8,8,4,2,2,2,2])
theorem cbb9_4510 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 11 0) bb9_4510=true := by decide +kernel
def bb9_4512 : Cover := (.fork 8 1 (.fork 13 0 (.four [8,8,5,2,1,1,1,1,1]) (.four [8,7,2,2,1,1,1,1,1,1,1,1,1])) (.four [7,5,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_4512 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 1 8) 11 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) 2 5) bb9_4512=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
