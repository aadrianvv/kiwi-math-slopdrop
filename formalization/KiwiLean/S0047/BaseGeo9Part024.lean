import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3392 : Cover := (.fork 10 1 (.four [7,4,4,4,3,3,1,1,1]) (.kernel 3 [7,5,5,5,3,3,3,2,2,2,2,1,1] [8,6,6,6,4,4,4,3,3,3,3,2,2]))
theorem cbb9_3392 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 4 4) bb9_3392=true := by decide +kernel
def bb9_3396 : Cover := (.fork 9 1 (.four [7,5,5,5,2,1,1,1,1]) (.four [7,5,4,2,2,2,2,2,2]))
theorem cbb9_3396 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) 0 7) 4 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 7 2) bb9_3396=true := by decide +kernel
def bb9_3399 : Cover := (.fork 1 5 (.fork 9 1 (.four [7,5,5,4,3,1,1,1,1]) (.four [5,5,4,3,3,3,2,2,1])) (.four [6,5,4,4,3,2,2,1,1]))
theorem cbb9_3399 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) 0 7) 4 5) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) bb9_3399=true := by decide +kernel
def bb9_3406 : Cover := (.four [9,3,3,3,3,3,2,1,1])
theorem cbb9_3406 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) 10 1) bb9_3406=true := by decide +kernel
def bb9_3408 : Cover := (.four [9,3,3,3,2,2,2,2,2])
theorem cbb9_3408 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) 8 2) bb9_3408=true := by decide +kernel
def bb9_3412 : Cover := (.four [7,3,3,3,3,3,2,2,2])
theorem cbb9_3412 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) 0 10) 0 9) 10 2) bb9_3412=true := by decide +kernel
def bb9_3414 : Cover := (.fork 2 3 (.fork 1 3 (.one [3,3,3,3,3,3,3,3,3,3,3,3]) (.four [5,3,3,3,3,3,3,3,2])) (.four [5,3,3,3,3,3,3,3,2]))
theorem cbb9_3414 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) 8 3) 10 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) 0 10) 0 9) 1 4) bb9_3414=true := by decide +kernel
def bb9_3419 : Cover := (.four [5,3,3,3,3,3,3,3,2])
theorem cbb9_3419 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) 8 3) 10 3) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) 0 10) 0 9) bb9_3419=true := by decide +kernel
def bb9_3420 : Cover := (.four [5,3,3,3,3,3,3,3,2])
theorem cbb9_3420 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) 8 3) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) 0 10) bb9_3420=true := by decide +kernel
def bb9_3421 : Cover := (.four [5,3,3,3,3,3,3,3,2])
theorem cbb9_3421 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 10 2) 8 3) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 4 3) bb9_3421=true := by decide +kernel
def bb9_3426 : Cover := (.four [6,4,4,4,2,2,2,2,2])
theorem cbb9_3426 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 2 4) 0 10) 0 9) 8 2) bb9_3426=true := by decide +kernel
def bb9_3427 : Cover := (.fork 1 4 (.fork 6 3 (.four [5,4,3,3,3,3,3,2,2]) (.four [5,4,4,4,4,3,2,1,1])) (.four [5,4,4,4,3,3,2,2,1]))
theorem cbb9_3427 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 2 4) 0 10) 0 9) bb9_3427=true := by decide +kernel
def bb9_3432 : Cover := (.fork 10 1 (.four [7,4,4,4,3,3,1,1,1]) (.four [5,4,4,3,3,3,2,2,2]))
theorem cbb9_3432 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 2 4) 0 10) bb9_3432=true := by decide +kernel
def bb9_3435 : Cover := (.fork 1 4 (.fork 9 1 (.four [9,4,4,4,3,1,1,1,1]) (.four [5,4,4,3,3,3,2,2,2])) (.four [6,4,4,4,3,2,2,2,1]))
theorem cbb9_3435 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 2 4) bb9_3435=true := by decide +kernel
def bb9_3443 : Cover := (.fork 0 9 (.fork 4 4 (.four [8,4,4,2,2,2,2,2,2]) (.four [9,5,4,2,2,2,2,1,1])) (.four [8,5,4,2,2,2,2,2,1]))
theorem cbb9_3443 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 1 5) 7 2) 0 10) bb9_3443=true := by decide +kernel
def bb9_3448 : Cover := (.four [10,4,4,2,2,2,2,1,1])
theorem cbb9_3448 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) 2 5) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 1 5) 7 2) bb9_3448=true := by decide +kernel
def bb9_3449 : Cover := (.fork 3 4 (.four [5,4,4,4,3,3,2,2,1]) (.four [6,5,4,4,3,2,2,1,1]))
theorem cbb9_3449 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) 2 5) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 1 5) bb9_3449=true := by decide +kernel
def bb9_3452 : Cover := (.four [5,5,4,4,3,2,2,2,1])
theorem cbb9_3452 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 0 9) 4 4) 2 5) 1 6) (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) bb9_3452=true := by decide +kernel
def bb9_3458 : Cover := (.fork 2 5 (.four [5,5,4,4,3,1,1,1,1,1,1,1]) (.four [6,6,3,3,3,1,1,1,1,1,1,1]))
theorem cbb9_3458 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 6 3) bb9_3458=true := by decide +kernel
def bb9_3463 : Cover := (.four [5,4,4,4,4,1,1,1,1,1,1,1])
theorem cbb9_3463 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 0 6) 4 4) bb9_3463=true := by decide +kernel
def bb9_3465 : Cover := (.four [5,5,5,5,1,1,1,1,1,1,1,1])
theorem cbb9_3465 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 0 6) 8 1) bb9_3465=true := by decide +kernel
def bb9_3467 : Cover := (.fork 5 4 (.kernel 4 [5,5,5,5,5,4,4,3,2,1,1,1,1,1] [5,5,5,5,5,4,4,4,3,1,1,1,1,1,1,1]) (.fork 14 0 (.four [5,5,5,5,3,1,1,1,1,1]) (.kernel 3 [5,5,5,5,5,5,4,2,2,1,1,1,1,1,1] [5,5,5,5,5,5,5,3,2,1,1,1,1,1,1,1])))
theorem cbb9_3467 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) 4 5) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 0 6) 0 5) bb9_3467=true := by decide +kernel
def bb9_3472 : Cover := (.fork 7 2 (.four [6,5,5,3,2,1,1,1,1,1,1,1]) (.four [6,5,4,4,3,1,1,1,1,1,1]))
theorem cbb9_3472 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) 4 5) 8 2) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 0 6) bb9_3472=true := by decide +kernel
def bb9_3477 : Cover := (.fork 3 4 (.kernel 4 [7,4,4,4,4,4,4,3,1,1,1,1,1,1] [7,5,5,4,4,4,4,4,4,1,1,1,1,1,1,1]) (.fork 8 1 (.four [6,5,5,4,1,1,1,1,1,1,1,1]) (.kernel 4 [7,5,5,5,4,4,4,2,2,1,1,1,1,1] [7,5,5,5,5,5,4,4,3,1,1,1,1,1,1,1])))
theorem cbb9_3477 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 1 5) 0 7) bb9_3477=true := by decide +kernel
def bb9_3482 : Cover := (.fork 2 4 (.kernel 4 [8,4,4,4,4,4,4,3,1,1,1,1,1,1] [8,5,4,4,4,4,4,4,4,1,1,1,1,1,1,1]) (.four [5,5,4,4,3,1,1,1,1,1,1,1]))
theorem cbb9_3482 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) 0 7) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) 1 5) bb9_3482=true := by decide +kernel
def bb9_3485 : Cover := (.four [5,5,4,4,3,1,1,1,1,1,1,1])
theorem cbb9_3485 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 6 4) 0 7) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 9 1) bb9_3485=true := by decide +kernel
def bb9_3488 : Cover := (.fork 0 6 (.four [5,5,5,3,2,2,1,1,1,1,1,1]) (.four [7,5,4,2,2,2,1,1,1,1,1,1]))
theorem cbb9_3488 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 8 2) 7 2) bb9_3488=true := by decide +kernel
def bb9_3491 : Cover := (.fork 3 4 (.kernel 3 [5,4,4,3,3,3,3,3,2,2,1,1,1,1] [8,6,6,4,4,4,4,4,2,2,1,1,1,1,1,1]) (.four [5,5,4,4,2,2,1,1,1,1,1,1]))
theorem cbb9_3491 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 9 2) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 8 2) bb9_3491=true := by decide +kernel
def bb9_3496 : Cover := (.fork 6 3 (.four [5,5,4,3,3,2,1,1,1,1,1,1]) (.kernel 3 [5,4,4,4,4,4,4,3,3,2,1,1,1,1] [6,6,5,5,5,4,4,4,4,2,1,1,1,1,1,1]))
theorem cbb9_3496 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 9 2) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 0 6) 9 2) bb9_3496=true := by decide +kernel
def bb9_3499 : Cover := (.fork 6 3 (.kernel 3 [5,5,4,3,3,3,3,3,3,3,1,1,1,1] [6,6,6,5,5,4,3,3,3,3,1,1,1,1,1,1]) (.fork 1 4 (.kernel 4 [4,4,4,4,4,4,4,3,3,3,1,1,1,1] [6,4,4,4,4,4,4,4,4,4,1,1,1,1,1,1]) (.kernel 3 [5,5,4,4,4,4,4,3,3,3,1,1,1,1] [6,6,5,5,4,4,4,4,4,3,1,1,1,1,1,1])))
theorem cbb9_3499 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 9 2) 8 3) 9 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) 0 6) bb9_3499=true := by decide +kernel
def bb9_3504 : Cover := (.kernel 3 [7,4,4,3,3,3,3,3,3,2,1,1,1,1] [8,6,6,5,5,4,4,4,4,3,1,1,1,1,1,1])
theorem cbb9_3504 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 9 2) 8 3) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 8) bb9_3504=true := by decide +kernel
def bb9_3509 : Cover := (.fork 3 4 (.four [6,4,4,4,3,1,1,1,1,1,1,1]) (.four [6,5,4,3,3,1,1,1,1,1,1,1]))
theorem cbb9_3509 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) 1 5) 0 9) 9 1) bb9_3509=true := by decide +kernel
def bb9_3512 : Cover := (.fork 2 4 (.fork 1 4 (.four [4,4,4,4,3,3,1,1,1,1,1,1]) (.four [5,4,4,3,3,3,1,1,1,1,1,1])) (.four [5,4,4,3,3,3,1,1,1,1,1,1]))
theorem cbb9_3512 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) 1 5) 0 9) bb9_3512=true := by decide +kernel
def bb9_3519 : Cover := (.four [6,4,4,4,3,1,1,1,1,1,1,1])
theorem cbb9_3519 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) 1 5) 2 4) 9 1) bb9_3519=true := by decide +kernel
def bb9_3520 : Cover := (.fork 1 4 (.four [5,4,4,3,3,3,1,1,1,1,1,1]) (.fork 4 3 (.four [7,3,3,3,3,3,1,1,1,1,1,1]) (.four [6,4,4,3,3,2,1,1,1,1,1,1])))
theorem cbb9_3520 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) 0 10) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) 1 5) 2 4) bb9_3520=true := by decide +kernel
def bb9_3525 : Cover := (.four [5,4,4,3,3,3,1,1,1,1,1,1])
theorem cbb9_3525 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 0 9) 0 10) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 10 1) 16 0) 0 10) 1 5) bb9_3525=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
