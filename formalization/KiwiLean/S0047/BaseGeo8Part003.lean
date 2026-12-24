import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0426 : Cover := (.four [3,2,2,2,2,2,2,2,2,1,1])
theorem cbb8_0426 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 1 6) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 6 2) 4 2) bb8_0426=true := by decide +kernel
def bb8_0427 : Cover := (.fork 11 1 (.four [4,3,2,2,2,2,2,1,1,1,1]) (.fork 0 5 (.kernel 3 [5,5,3,3,3,2,2,2,2,2,2,2,1] [5,5,3,3,3,3,2,2,2,2,2,2,2,1,1]) (.four [3,3,2,2,2,2,2,2,2,1])))
theorem cbb8_0427 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 6 2) bb8_0427=true := by decide +kernel
def bb8_0434 : Cover := (.four [4,3,3,3,2,2,2,2])
theorem cbb8_0434 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 12 0) 8 2) bb8_0434=true := by decide +kernel
def bb8_0436 : Cover := (.fork 9 2 (.fork 1 5 (.kernel 3 [6,5,3,3,3,3,3,3,3,2,2] [6,5,3,3,3,3,3,3,3,2,2]) (.four [6,3,3,3,3,2,1])) (.kernel 3 [5,5,3,3,3,3,3,3,3,3,1] [6,5,3,3,3,3,3,3,3,3,2]))
theorem cbb8_0436 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 6 3) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 12 0) 11 0) bb8_0436=true := by decide +kernel
def bb8_0441 : Cover := (.fork 0 5 (.kernel 3 [5,5,3,3,3,3,3,3,3,2,1,1] [5,5,3,3,3,3,3,3,3,3,2,1]) (.four [5,3,3,3,3,2,1,1]))
theorem cbb8_0441 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 6 3) 8 3) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 12 0) bb8_0441=true := by decide +kernel
def bb8_0444 : Cover := (.fork 9 1 (.four [3,3,3,3,3,1,1,1,1,1,1]) (.fork 0 5 (.kernel 3 [5,5,3,3,3,3,3,2,2,2,1,1,1] [5,5,3,3,3,3,3,3,3,2,2,2,1,1,1]) (.four [3,3,3,3,2,2,2,1,1,1])))
theorem cbb8_0444 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 6 3) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) bb8_0444=true := by decide +kernel
def bb8_0451 : Cover := (.fork 1 5 (.fork 0 5 (.kernel 3 [5,5,4,3,3,3,3,3,2,1,1] [5,5,4,3,3,3,3,3,3,3,1,1,1]) (.kernel 3 [6,5,4,3,3,3,3,2,2,1,1] [6,5,4,3,3,3,3,3,3,2,1,1,1])) (.four [4,3,3,3,3,2,1,1,1]))
theorem cbb8_0451 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 10 1) 13 0) bb8_0451=true := by decide +kernel
def bb8_0456 : Cover := (.four [3,3,3,3,2,2,1,1,1,1,1])
theorem cbb8_0456 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 4) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 10 1) bb8_0456=true := by decide +kernel
def bb8_0458 : Cover := (.fork 5 2 (.four [5,2,2,2,2,2,2,1,1,1,1]) (.fork 0 5 (.kernel 3 [5,5,4,3,3,3,2,2,2,2,2] [5,5,4,3,3,3,3,3,3,2,2,1,1,1]) (.four [4,3,3,3,2,2,2,1,1])))
theorem cbb8_0458 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 4) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 11 1) bb8_0458=true := by decide +kernel
def bb8_0463 : Cover := (.fork 13 0 (.four [3,3,3,2,2,2,2,2,2]) (.fork 0 5 (.kernel 3 [5,5,4,2,2,2,2,2,2,2,2,2,1,1] [5,5,4,3,3,2,2,2,2,2,2,2,2,2,1]) (.four [3,2,2,2,2,2,2,2,2,1,1])))
theorem cbb8_0463 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 4) 10 2) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) bb8_0463=true := by decide +kernel
def bb8_0470 : Cover := (.four [5,4,2,2,2,1,1,1,1,1,1])
theorem cbb8_0470 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 6 2) 9 1) bb8_0470=true := by decide +kernel
def bb8_0472 : Cover := (.fork 1 5 (.kernel 3 [5,5,4,4,3,2,2,2,2,2,1] [6,5,4,4,4,4,2,2,2,2,2,2]) (.four [5,3,3,2,2,2,2,2]))
theorem cbb8_0472 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 6 2) 12 0) bb8_0472=true := by decide +kernel
def bb8_0475 : Cover := (.fork 0 5 (.kernel 3 [5,5,4,4,2,2,2,2,2,2,1,1,1] [5,5,4,4,4,3,2,2,2,2,2,2,2,1,1]) (.fork 4 2 (.four [4,2,2,2,2,2,2,2,1,1,1]) (.four [5,3,2,2,2,2,2,1,1,1])))
theorem cbb8_0475 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) 9 2) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 6 2) bb8_0475=true := by decide +kernel
def bb8_0481 : Cover := (.fork 5 3 (.four [5,3,3,3,1,1,1,1,1,1,1]) (.four [4,4,4,3,1,1,1,1,1,1]))
theorem cbb8_0481 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 8 1) bb8_0481=true := by decide +kernel
def bb8_0485 : Cover := (.fork 0 5 (.kernel 3 [5,5,4,4,3,3,3,2,2,1,1] [5,5,4,4,3,3,3,3,3,2,2,1,1,1]) (.fork 7 2 (.four [5,3,3,2,2,2,2,1,1]) (.four [5,3,3,3,3,2,1,1])))
theorem cbb8_0485 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) 6 3) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 4 3) bb8_0485=true := by decide +kernel
def bb8_0491 : Cover := (.fork 5 3 (.fork 7 2 (.kernel 3 [5,5,4,4,4,3,3,2,2,1,1] [5,5,4,4,4,3,3,2,2,2,2,1,1]) (.four [5,3,3,3,3,2,1,1])) (.four [4,4,4,3,2,2,1,1]))
theorem cbb8_0491 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) 6 3) 8 2) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 0 5) bb8_0491=true := by decide +kernel
def bb8_0496 : Cover := (.four [5,4,3,3,2,2,1,1])
theorem cbb8_0496 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 3 4) 6 3) 8 2) 4 4) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) bb8_0496=true := by decide +kernel
def bb8_0497 : Cover := (.fork 2 3 (.kernel 2 [5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,6,3,3,3,3,3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 4 2 (.kernel 2 [5,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,6,4,4,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.kernel 2 [5,5,4,3,3,1,1,1,1,1,1,1,1,1,1,1] [6,6,4,4,4,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb8_0497 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) bb8_0497=true := by decide +kernel
def bb8_0506 : Cover := (.fork 5 3 (.four [5,5,3,3,1,1,1,1,1]) (.fork 6 2 (.four [5,5,4,2,1,1,1,1,1]) (.four [5,4,4,3,1,1,1,1,1])))
theorem cbb8_0506 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) 8 1) 1 5) 0 5) bb8_0506=true := by decide +kernel
def bb8_0511 : Cover := (.fork 7 1 (.four [6,5,4,1,1,1,1,1,1]) (.four [6,4,3,3,1,1,1,1,1]))
theorem cbb8_0511 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) 8 1) 1 5) bb8_0511=true := by decide +kernel
def bb8_0514 : Cover := (.four [6,4,3,3,1,1,1,1,1])
theorem cbb8_0514 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) 8 1) bb8_0514=true := by decide +kernel
def bb8_0516 : Cover := (.four [5,2,2,2,2,2,2,2,2])
theorem cbb8_0516 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) 5 2) bb8_0516=true := by decide +kernel
def bb8_0519 : Cover := (.fork 4 3 (.four [5,3,3,3,3,1,1,1,1]) (.four [5,4,3,3,2,1,1,1,1]))
theorem cbb8_0519 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 8 2) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) 0 5) 9 1) bb8_0519=true := by decide +kernel
def bb8_0522 : Cover := (.fork 6 2 (.fork 10 1 (.kernel 3 [5,5,5,4,3,3,2,2,2,2,1] [5,5,5,5,4,4,2,2,2,2,1,1,1]) (.kernel 3 [5,5,5,3,3,3,2,2,2,2,2] [5,5,5,5,4,3,2,2,2,2,2,2,1])) (.kernel 3 [5,5,5,3,3,3,3,2,2,2,1] [5,5,5,5,4,3,3,3,3,2,2,1,1]))
theorem cbb8_0522 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 8 2) 5 3) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) 0 5) bb8_0522=true := by decide +kernel
def bb8_0528 : Cover := (.fork 1 5 (.fork 7 2 (.kernel 3 [6,5,5,3,3,3,2,2,2,1,1] [6,5,5,3,3,3,3,2,2,2,2,1,1]) (.four [5,3,3,3,3,2,1,1])) (.four [4,3,3,3,2,2,2,1,1]))
theorem cbb8_0528 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 8 2) 5 3) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) 3 3) bb8_0528=true := by decide +kernel
def bb8_0533 : Cover := (.fork 1 5 (.fork 4 3 (.four [4,3,3,3,2,2,2,1,1]) (.four [6,4,3,2,2,2,1,1])) (.four [6,4,3,2,2,2,1,1]))
theorem cbb8_0533 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 8 2) 5 3) 0 6) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 13 0) bb8_0533=true := by decide +kernel
def bb8_0540 : Cover := (.four [5,5,3,1,1,1,1,1,1,1,1])
theorem cbb8_0540 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 15 0) 7 1) bb8_0540=true := by decide +kernel
def bb8_0543 : Cover := (.fork 1 5 (.kernel 3 [5,5,5,2,2,2,2,2,2,2,1,1,1,1] [6,5,5,3,2,2,2,2,2,2,2,2,2,1,1]) (.four [5,2,2,2,2,2,2,1,1,1,1]))
theorem cbb8_0543 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 7 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 15 0) 3 3) 4 2) bb8_0543=true := by decide +kernel
def bb8_0546 : Cover := (.fork 0 5 (.kernel 3 [5,5,5,3,3,2,2,2,1,1,1,1,1,1] [5,5,5,3,3,3,3,3,2,2,2,1,1,1,1]) (.four [4,3,3,2,2,2,1,1,1,1,1]))
theorem cbb8_0546 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 7 2) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 15 0) 3 3) bb8_0546=true := by decide +kernel
def bb8_0549 : Cover := (.fork 0 5 (.kernel 3 [5,5,5,4,2,2,2,2,1,1,1,1,1,1] [5,5,5,5,4,3,3,2,2,2,2,1,1,1,1]) (.four [5,3,2,2,2,2,1,1,1,1,1]))
theorem cbb8_0549 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 7 2) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 15 0) bb8_0549=true := by decide +kernel
def bb8_0555 : Cover := (.kernel 2 [5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,5,5,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0555 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 3 3) 6 1) 1 5) bb8_0555=true := by decide +kernel
def bb8_0556 : Cover := (.fork 2 5 (.kernel 2 [6,6,5,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,6,5,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 3 2 (.four [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb8_0556 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 15 1) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 3 3) 6 1) bb8_0556=true := by decide +kernel
def bb8_0561 : Cover := (.fork 0 5 (.kernel 2 [5,5,5,2,2,2,2,1,1,1,1,1,1,1,1,1] [5,5,5,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.fork 1 5 (.kernel 2 [6,5,5,2,2,2,2,1,1,1,1,1,1,1,1,1] [6,5,5,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [4,2,2,2,2,1,1,1,1,1,1,1,1,1])))
theorem cbb8_0561 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 15 1) 6 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 3 3) bb8_0561=true := by decide +kernel
def bb8_0567 : Cover := (.fork 5 1 (.fork 1 5 (.kernel 2 [5,5,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,5,5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,2,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0567 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 15 1) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 4 2) bb8_0567=true := by decide +kernel
def bb8_0572 : Cover := (.fork 0 5 (.kernel 2 [5,5,5,4,3,1,1,1,1,1,1,1,1,1,1,1] [5,5,5,5,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,3,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0572 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 2 5) 13 1) 15 1) 3 4) 4 3) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) bb8_0572=true := by decide +kernel
def bb8_0578 : Cover := (.fork 1 6 (.fork 4 3 (.four [7,3,3,1,1,1,1,1,1,1,1]) (.four [5,4,4,1,1,1,1,1,1,1,1])) (.four [6,4,3,1,1,1,1,1,1,1,1]))
theorem cbb8_0578 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) 15 0) bb8_0578=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
