import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0420 : Cover := (.fork 6 0 (.four [16,7,5]) (.four [16,6,3,1,1,1]))
theorem cbb9_0420 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 0 16) (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) bb9_0420=true := by decide +kernel
def bb9_0428 : Cover := (.fork 15 0 (.four [7,5,5,3,2,1,1,1,1,1,1]) (.four [6,5,4,3,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0428 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 5 3) bb9_0428=true := by decide +kernel
def bb9_0434 : Cover := (.four [7,6,5,4,1,1,1,1,1,1])
theorem cbb9_0434 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 6 1) 14 0) bb9_0434=true := by decide +kernel
def bb9_0437 : Cover := (.fork 5 4 (.four [6,6,5,2,1,1,1,1,1,1,1,1,1]) (.fork 0 7 (.four [6,6,6,1,1,1,1,1,1,1,1,1,1]) (.four [8,5,5,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_0437 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 6 1) 1 6) 0 9) bb9_0437=true := by decide +kernel
def bb9_0442 : Cover := (.four [10,5,3,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_0442 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 14 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 6 1) 1 6) bb9_0442=true := by decide +kernel
def bb9_0443 : Cover := (.four [7,7,4,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_0443 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 14 1) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 6 1) bb9_0443=true := by decide +kernel
def bb9_0446 : Cover := (.fork 15 0 (.four [7,6,5,3,1,1,1,1,1,1,1]) (.four [6,5,5,3,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0446 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 3 5) 0 9) bb9_0446=true := by decide +kernel
def bb9_0450 : Cover := (.fork 2 5 (.four [10,5,3,1,1,1,1,1,1,1,1,1,1]) (.fork 4 4 (.four [10,6,3,1,1,1,1,1,1,1,1,1]) (.four [10,6,5,1,1,1,1,1,1,1])))
theorem cbb9_0450 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 3 5) 0 10) bb9_0450=true := by decide +kernel
def bb9_0456 : Cover := (.fork 4 4 (.four [11,5,2,1,1,1,1,1,1,1,1,1,1]) (.four [11,5,4,1,1,1,1,1,1,1,1]))
theorem cbb9_0456 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 2) 0 10) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 3 5) 1 6) bb9_0456=true := by decide +kernel
def bb9_0459 : Cover := (.fork 2 5 (.four [11,6,2,1,1,1,1,1,1,1,1,1]) (.four [11,7,3,1,1,1,1,1,1,1]))
theorem cbb9_0459 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 2) 0 10) 0 11) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) 3 5) bb9_0459=true := by decide +kernel
def bb9_0462 : Cover := (.fork 12 0 (.four [7,6,6,5,1,1,1,1]) (.four [6,6,6,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0462 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 2) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 6 2) bb9_0462=true := by decide +kernel
def bb9_0469 : Cover := (.four [6,5,5,3,1,1,1,1,1,1,1,1,1])
theorem cbb9_0469 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 1 6) 5 4) 0 7) bb9_0469=true := by decide +kernel
def bb9_0470 : Cover := (.fork 4 4 (.four [8,5,5,1,1,1,1,1,1,1,1,1,1]) (.fork 6 3 (.four [8,5,5,1,1,1,1,1,1,1,1,1,1]) (.four [8,5,5,2,1,1,1,1,1,1,1,1])))
theorem cbb9_0470 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 1 6) 5 4) bb9_0470=true := by decide +kernel
def bb9_0476 : Cover := (.fork 6 4 (.four [6,5,5,3,1,1,1,1,1,1,1,1,1]) (.fork 0 6 (.four [5,5,5,4,1,1,1,1,1,1,1,1,1]) (.four [7,5,5,4,1,1,1,1,1,1,1])))
theorem cbb9_0476 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 5 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 1 6) 3 5) bb9_0476=true := by decide +kernel
def bb9_0481 : Cover := (.four [6,6,6,3,1,1,1,1,1,1,1])
theorem cbb9_0481 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 5 5) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 1 6) bb9_0481=true := by decide +kernel
def bb9_0485 : Cover := (.fork 3 5 (.four [7,7,4,1,1,1,1,1,1,1,1,1,1]) (.four [7,7,6,1,1,1,1,1,1,1,1]))
theorem cbb9_0485 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 6 3) 0 7) 2 6) bb9_0485=true := by decide +kernel
def bb9_0488 : Cover := (.fork 12 0 (.four [7,7,7,3,1,1,1,1]) (.four [7,7,5,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0488 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 1 7) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 6 3) 0 7) bb9_0488=true := by decide +kernel
def bb9_0491 : Cover := (.fork 3 5 (.fork 4 4 (.four [8,7,3,1,1,1,1,1,1,1,1,1,1]) (.four [8,7,5,1,1,1,1,1,1,1,1])) (.four [8,7,6,1,1,1,1,1,1,1]))
theorem cbb9_0491 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 1 7) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) 6 3) bb9_0491=true := by decide +kernel
def bb9_0496 : Cover := (.fork 12 0 (.four [7,7,5,5,1,1,1,1]) (.fork 0 7 (.four [7,6,5,1,1,1,1,1,1,1,1,1,1]) (.four [8,6,4,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_0496 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 1 7) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 8) bb9_0496=true := by decide +kernel
def bb9_0504 : Cover := (.four [9,5,4,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_0504 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 2 5) 4 4) 6 3) bb9_0504=true := by decide +kernel
def bb9_0505 : Cover := (.fork 0 10 (.four [9,5,4,1,1,1,1,1,1,1,1,1,1]) (.fork 1 5 (.four [10,4,4,1,1,1,1,1,1,1,1,1,1]) (.four [11,5,4,1,1,1,1,1,1,1,1])))
theorem cbb9_0505 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 0 9) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 2 5) 4 4) bb9_0505=true := by decide +kernel
def bb9_0510 : Cover := (.fork 5 4 (.fork 6 3 (.four [9,5,5,1,1,1,1,1,1,1,1,1]) (.four [9,5,5,2,1,1,1,1,1,1,1])) (.four [9,5,5,2,1,1,1,1,1,1,1]))
theorem cbb9_0510 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 0 9) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 2 5) bb9_0510=true := by decide +kernel
def bb9_0516 : Cover := (.fork 3 5 (.fork 4 4 (.four [9,6,4,1,1,1,1,1,1,1,1,1]) (.four [9,6,6,1,1,1,1,1,1,1])) (.four [9,6,6,1,1,1,1,1,1,1]))
theorem cbb9_0516 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 0 9) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) 0 9) bb9_0516=true := by decide +kernel
def bb9_0521 : Cover := (.four [10,6,4,1,1,1,1,1,1,1,1])
theorem cbb9_0521 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 5 4) 6 3) 0 9) 2 6) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 11) bb9_0521=true := by decide +kernel
def bb9_0524 : Cover := (.fork 14 0 (.four [12,5,4,1,1,1,1,1,1,1]) (.four [10,4,4,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0524 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) 0 12) bb9_0524=true := by decide +kernel
def bb9_0528 : Cover := (.fork 14 0 (.four [12,5,4,1,1,1,1,1,1,1]) (.four [10,4,4,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0528 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) 1 6) bb9_0528=true := by decide +kernel
def bb9_0533 : Cover := (.fork 15 0 (.four [13,6,1,1,1,1,1,1,1,1,1]) (.four [13,4,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0533 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) 4 3) 6 1) bb9_0533=true := by decide +kernel
def bb9_0537 : Cover := (.fork 3 4 (.four [13,3,2,1,1,1,1,1,1,1,1,1,1]) (.fork 2 6 (.four [13,4,2,1,1,1,1,1,1,1,1,1]) (.four [13,6,2,1,1,1,1,1,1,1])))
theorem cbb9_0537 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) 1 7) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) 4 3) 5 2) bb9_0537=true := by decide +kernel
def bb9_0543 : Cover := (.fork 2 5 (.four [13,3,2,1,1,1,1,1,1,1,1,1,1]) (.four [13,5,2,1,1,1,1,1,1,1,1]))
theorem cbb9_0543 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) 1 7) 6 2) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) 4 3) 6 2) bb9_0543=true := by decide +kernel
def bb9_0546 : Cover := (.fork 2 5 (.four [12,3,3,1,1,1,1,1,1,1,1,1,1]) (.four [13,5,3,1,1,1,1,1,1,1]))
theorem cbb9_0546 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) 1 7) 6 2) 5 3) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) 4 3) bb9_0546=true := by decide +kernel
def bb9_0549 : Cover := (.fork 12 0 (.four [13,6,4,1,1,1,1,1]) (.four [11,4,3,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0549 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 13) 1 7) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) bb9_0549=true := by decide +kernel
def bb9_0556 : Cover := (.fork 1 5 (.fork 6 2 (.four [14,5,2,1,1,1,1,1,1,1]) (.four [13,4,4,1,1,1,1,1,1,1])) (.four [12,5,4,1,1,1,1,1,1,1]))
theorem cbb9_0556 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 14) 1 6) 14 0) 2 5) bb9_0556=true := by decide +kernel
def bb9_0561 : Cover := (.four [14,4,3,1,1,1,1,1,1,1])
theorem cbb9_0561 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 14) 1 6) 14 0) bb9_0561=true := by decide +kernel
def bb9_0562 : Cover := (.four [11,4,3,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_0562 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 14) 1 6) bb9_0562=true := by decide +kernel
def bb9_0563 : Cover := (.fork 13 0 (.four [14,4,4,1,1,1,1,1,1]) (.four [11,4,3,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0563 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 14) bb9_0563=true := by decide +kernel
def bb9_0568 : Cover := (.fork 15 0 (.four [14,3,3,1,1,1,1,1,1,1,1]) (.four [12,3,3,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0568 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 1 6) 4 3) bb9_0568=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
