import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3526 : Cover := (.fork 4 3 (.four [7,3,3,3,3,3,1,1,1,1,1,1]) (.four [5,4,4,4,3,2,1,1,1,1,1,1]))
theorem cbb9_3526 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) bb9_3526=true := by decide +kernel
def bb9_3529 : Cover := (.fork 3 3 (.four [7,3,3,3,3,3,1,1,1,1,1,1]) (.fork 8 1 (.four [8,4,4,4,1,1,1,1,1,1,1,1]) (.four [5,4,4,3,3,3,1,1,1,1,1,1])))
theorem cbb9_3529 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) bb9_3529=true := by decide +kernel
def bb9_3536 : Cover := (.four [5,3,3,3,3,3,1,1,1,1,1,1,1,1])
theorem cbb9_3536 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) 4 3) bb9_3536=true := by decide +kernel
def bb9_3538 : Cover := (.kernel 2 [4,4,4,4,4,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,6,5,5,4,4,4,3,1,1,1,1,1,1,1,1])
theorem cbb9_3538 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) 0 6) bb9_3538=true := by decide +kernel
def bb9_3540 : Cover := (.four [5,3,3,3,3,3,1,1,1,1,1,1,1,1])
theorem cbb9_3540 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 4 4) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) 5 3) bb9_3540=true := by decide +kernel
def bb9_3542 : Cover := (.four [6,4,4,4,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3542 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 4 4) 0 7) 5 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) 8 1) bb9_3542=true := by decide +kernel
def bb9_3544 : Cover := (.fork 6 3 (.four [5,4,3,3,3,2,1,1,1,1,1,1,1,1]) (.fork 0 7 (.kernel 2 [7,4,4,4,4,4,4,2,2,1,1,1,1,1,1,1,1] [7,4,4,4,4,4,4,4,3,2,1,1,1,1,1,1,1,1]) (.four [5,4,4,3,2,2,1,1,1,1,1,1,1,1])))
theorem cbb9_3544 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 4 4) 0 7) 5 4) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) 1 4) bb9_3544=true := by decide +kernel
def bb9_3549 : Cover := (.four [4,4,4,3,3,2,1,1,1,1,1,1,1,1])
theorem cbb9_3549 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 4 4) 0 7) 5 4) 8 2) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 18 0) bb9_3549=true := by decide +kernel
def bb9_3553 : Cover := (.kernel 2 [5,4,4,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1] [7,6,6,5,5,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3553 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) 7 2) 0 7) bb9_3553=true := by decide +kernel
def bb9_3555 : Cover := (.fork 3 3 (.four [8,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_3555 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) 7 2) 8 1) bb9_3555=true := by decide +kernel
def bb9_3559 : Cover := (.fork 9 1 (.fork 0 10 (.four [6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1])) (.four [6,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_3559 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 0 8) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) 7 2) 1 4) bb9_3559=true := by decide +kernel
def bb9_3564 : Cover := (.four [6,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3564 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 0 8) 8 2) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) 7 2) bb9_3564=true := by decide +kernel
def bb9_3566 : Cover := (.kernel 2 [4,4,3,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1] [6,6,6,5,5,4,4,4,3,3,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3566 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 7 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) 0 6) bb9_3566=true := by decide +kernel
def bb9_3568 : Cover := (.fork 0 8 (.kernel 2 [7,3,3,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1] [8,4,4,4,4,4,4,3,3,3,1,1,1,1,1,1,1,1,1,1]) (.fork 19 0 (.four [4,3,3,3,3,3,1,1,1,1,1,1,1,1,1]) (.four [4,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_3568 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 7 3) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) 1 4) bb9_3568=true := by decide +kernel
def bb9_3573 : Cover := (.fork 0 7 (.kernel 2 [7,5,3,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1] [7,6,6,5,4,4,3,3,3,3,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_3573 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 7 3) 0 7) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 20 0) bb9_3573=true := by decide +kernel
def bb9_3579 : Cover := (.kernel 2 [4,4,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,6,6,5,4,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3579 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) 22 0) 0 6) bb9_3579=true := by decide +kernel
def bb9_3580 : Cover := (.fork 1 4 (.fork 0 8 (.kernel 2 [7,4,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] [8,4,4,4,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_3580 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) 22 0) bb9_3580=true := by decide +kernel
def bb9_3586 : Cover := (.kernel 2 [3,3,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [5,5,5,4,4,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3586 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 22 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) 0 5) bb9_3586=true := by decide +kernel
def bb9_3588 : Cover := (.kernel 2 [6,3,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,6,5,4,4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3588 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 22 1) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) 0 6) bb9_3588=true := by decide +kernel
def bb9_3590 : Cover := (.kernel 2 [7,3,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,6,4,4,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3590 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 22 1) 0 6) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) 0 7) bb9_3590=true := by decide +kernel
def bb9_3591 : Cover := (.fork 1 3 (.fork 0 8 (.kernel 2 [8,3,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [8,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_3591 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 22 1) 0 6) 0 7) 0 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 7 2) bb9_3591=true := by decide +kernel
def bb9_3597 : Cover := (.kernel 2 [3,3,3,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1] [5,5,5,5,4,4,4,4,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3597 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 0 5) bb9_3597=true := by decide +kernel
def bb9_3599 : Cover := (.kernel 2 [6,3,3,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,6,5,4,4,4,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3599 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 0 6) bb9_3599=true := by decide +kernel
def bb9_3601 : Cover := (.kernel 2 [7,3,3,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,6,5,4,4,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3601 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 0 7) bb9_3601=true := by decide +kernel
def bb9_3603 : Cover := (.four [3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3603 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) 0 7) 0 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 8 1) bb9_3603=true := by decide +kernel
def bb9_3606 : Cover := (.kernel 2 [8,3,3,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1] [8,3,3,3,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_3606 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) 0 7) 0 8) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 1 3) 0 8) bb9_3606=true := by decide +kernel
def bb9_3607 : Cover := (.fork 0 9 (.fork 8 2 (.four [3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [5,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_3607 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) 0 7) 0 8) 8 2) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 1 3) bb9_3607=true := by decide +kernel
def bb9_3612 : Cover := (.fork 0 8 (.kernel 2 [8,4,3,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1] [8,5,4,3,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_3612 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 16 1) 18 1) 20 1) 7 3) 0 6) 0 7) 0 8) 8 2) 1 4) (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) bb9_3612=true := by decide +kernel
def bb9_3621 : Cover := (.four [4,3,3,3,3,2,2,2,2,2,2])
theorem cbb9_3621 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) 0 10) 15 0) bb9_3621=true := by decide +kernel
def bb9_3623 : Cover := (.kernel 3 [5,3,3,3,3,3,3,2,2,2,2,2,1,1,1,1] [8,6,3,3,3,3,3,3,3,2,2,2,2,2,2,2])
theorem cbb9_3623 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) 0 10) 0 8) bb9_3623=true := by decide +kernel
def bb9_3626 : Cover := (.fork 1 3 (.fork 7 2 (.four [4,3,3,2,2,2,2,2,2,2,2,2]) (.four [3,3,3,3,3,2,2,2,2,2,2,1])) (.four [3,3,3,3,3,2,2,2,2,2,2,1]))
theorem cbb9_3626 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 15 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) 0 10) 0 9) 1 4) bb9_3626=true := by decide +kernel
def bb9_3631 : Cover := (.four [4,3,3,3,3,2,2,2,2,2,1,1])
theorem cbb9_3631 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 15 1) 0 9) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) 0 10) 0 9) bb9_3631=true := by decide +kernel
def bb9_3632 : Cover := (.four [3,3,3,3,3,2,2,2,2,2,2,1])
theorem cbb9_3632 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 15 1) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) 0 10) bb9_3632=true := by decide +kernel
def bb9_3633 : Cover := (.four [3,3,3,3,3,2,2,2,2,2,2,1])
theorem cbb9_3633 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 9 2) bb9_3633=true := by decide +kernel
def bb9_3635 : Cover := (.fork 15 0 (.kernel 3 [3,3,3,3,3,3,3,3,3,3,2,2,1,1] [7,6,3,3,3,3,3,3,3,3,3,3,3,3,3]) (.kernel 3 [3,3,3,3,3,3,3,3,3,3,2,1,1,1,1,1] [7,6,3,3,3,3,3,3,3,3,3,3,3,3,2,2]))
theorem cbb9_3635 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 0 7) bb9_3635=true := by decide +kernel
def bb9_3639 : Cover := (.fork 0 9 (.fork 0 8 (.kernel 3 [8,3,3,3,3,3,3,3,3,3,2,1,1,1] [8,6,3,3,3,3,3,3,3,3,2,2,2,2,2,1]) (.four [3,3,3,3,3,3,2,2,2,2,1,1])) (.four [3,3,3,3,3,3,2,2,2,2,1,1]))
theorem cbb9_3639 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 10 2) bb9_3639=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
