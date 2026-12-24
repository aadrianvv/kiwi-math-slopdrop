import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_5516 : Cover := (.fork 2 4 (.fork 1 10 (.four [11,2,2,2,2,2,2,2,1,1,1]) (.four [14,2,2,2,2,2,2,1,1])) (.four [14,2,2,2,2,2,2,1,1]))
theorem cbb9_5516 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) 0 14) (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) bb9_5516=true := by decide +kernel
def bb9_5524 : Cover := (.fork 0 15 (.fork 1 9 (.four [10,2,2,2,2,2,2,2,1,1,1,1]) (.four [11,2,2,2,2,2,2,2,1,1,1])) (.four [11,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5524 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 2 3) 0 16) 1 10) bb9_5524=true := by decide +kernel
def bb9_5530 : Cover := (.fork 9 1 (.fork 0 15 (.four [15,2,2,2,2,1,1,1,1,1]) (.four [16,2,2,2,2,1,1,1,1])) (.four [14,2,2,2,2,2,2,1,1]))
theorem cbb9_5530 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) 1 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 2 3) 0 16) 2 2) bb9_5530=true := by decide +kernel
def bb9_5535 : Cover := (.four [14,2,2,2,2,2,2,1,1])
theorem cbb9_5535 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) 1 11) 2 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 2 3) 0 16) bb9_5535=true := by decide +kernel
def bb9_5536 : Cover := (.fork 2 2 (.fork 10 0 (.four [17,3,2,2,2,2]) (.four [13,2,2,2,2,2,2,1,1,1])) (.four [14,2,2,2,2,2,2,1,1]))
theorem cbb9_5536 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) 0 17) (upperCut (upperCut (fun _=>tri 9) 4 2) 2 3) bb9_5536=true := by decide +kernel
def bb9_5542 : Cover := (.fork 0 15 (.fork 10 0 (.four [15,5,2,2,2,2]) (.four [13,2,2,2,2,2,2,1,1,1])) (.four [14,2,2,2,2,2,2,1,1]))
theorem cbb9_5542 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) 2 4) (upperCut (upperCut (fun _=>tri 9) 4 2) 3 2) bb9_5542=true := by decide +kernel
def bb9_5547 : Cover := (.four [14,2,2,2,2,2,2,1,1])
theorem cbb9_5547 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 15) 2 4) 3 3) (upperCut (fun _=>tri 9) 4 2) bb9_5547=true := by decide +kernel
def bb9_5551 : Cover := (.four [13,7,2,2,2,2])
theorem cbb9_5551 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) 6 2) bb9_5551=true := by decide +kernel
def bb9_5555 : Cover := (.fork 1 9 (.four [13,5,4,2,2,2]) (.four [13,6,3,2,2,2]))
theorem cbb9_5555 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) 7 2) 0 14) 0 13) bb9_5555=true := by decide +kernel
def bb9_5558 : Cover := (.fork 1 8 (.four [14,4,4,2,2,2]) (.four [14,5,3,2,2,2]))
theorem cbb9_5558 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) 7 2) 0 14) bb9_5558=true := by decide +kernel
def bb9_5561 : Cover := (.four [15,4,3,2,2,2])
theorem cbb9_5561 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) 0 15) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) 7 2) bb9_5561=true := by decide +kernel
def bb9_5564 : Cover := (.fork 0 13 (.fork 1 9 (.four [13,5,4,3,3]) (.four [13,6,3,3,3])) (.four [14,5,3,3,3]))
theorem cbb9_5564 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) 7 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) 9 0) 0 14) bb9_5564=true := by decide +kernel
def bb9_5569 : Cover := (.four [15,4,3,3,3])
theorem cbb9_5569 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) 7 3) 0 15) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) 9 0) bb9_5569=true := by decide +kernel
def bb9_5570 : Cover := (.four [12,4,3,3,3,3])
theorem cbb9_5570 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 6 3) 7 3) 9 1) (upperCut (upperCut (fun _=>tri 9) 2 4) 10 0) bb9_5570=true := by decide +kernel
def bb9_5574 : Cover := (.fork 6 2 (.fork 1 9 (.four [11,3,2,2,2,1,1,1,1,1,1,1,1]) (.four [13,4,2,2,2,1,1,1,1,1])) (.four [10,3,3,3,3,1,1,1,1,1,1]))
theorem cbb9_5574 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) 2 3) 0 14) bb9_5574=true := by decide +kernel
def bb9_5579 : Cover := (.four [10,3,3,3,3,1,1,1,1,1,1])
theorem cbb9_5579 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 0 15) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) 2 3) bb9_5579=true := by decide +kernel
def bb9_5583 : Cover := (.fork 0 13 (.fork 1 9 (.four [13,2,2,2,2,1,1,1,1,1,1,1]) (.four [13,5,2,2,2,1,1,1,1])) (.four [14,2,2,2,2,1,1,1,1,1,1]))
theorem cbb9_5583 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) 3 3) 5 2) 0 14) bb9_5583=true := by decide +kernel
def bb9_5588 : Cover := (.four [15,2,2,2,2,1,1,1,1,1])
theorem cbb9_5588 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 2 4) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) 3 3) 5 2) bb9_5588=true := by decide +kernel
def bb9_5589 : Cover := (.four [10,3,3,3,3,1,1,1,1,1,1])
theorem cbb9_5589 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 2 4) 5 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) 3 3) bb9_5589=true := by decide +kernel
def bb9_5590 : Cover := (.four [9,4,3,3,3,1,1,1,1,1,1])
theorem cbb9_5590 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 2 4) 3 4) (upperCut (upperCut (fun _=>tri 9) 2 4) 9 1) bb9_5590=true := by decide +kernel
def bb9_5595 : Cover := (.fork 1 7 (.fork 7 2 (.four [10,3,3,2,2,2,1,1,1,1,1,1]) (.four [10,3,3,3,3,3,1,1,1])) (.four [9,3,3,3,3,2,1,1,1,1,1]))
theorem cbb9_5595 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 2 3) 10 1) 0 13) 1 8) bb9_5595=true := by decide +kernel
def bb9_5600 : Cover := (.four [11,3,3,3,2,2,1,1,1,1])
theorem cbb9_5600 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 9 2) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 2 3) 10 1) 0 13) bb9_5600=true := by decide +kernel
def bb9_5601 : Cover := (.four [9,3,3,3,3,2,1,1,1,1,1])
theorem cbb9_5601 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 9 2) 0 14) (upperCut (upperCut (upperCut (fun _=>tri 9) 2 4) 2 3) 10 1) bb9_5601=true := by decide +kernel
def bb9_5602 : Cover := (.four [6,3,3,3,3,2,2,2,2,1,1])
theorem cbb9_5602 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 9 2) 10 2) (upperCut (upperCut (fun _=>tri 9) 2 4) 2 3) bb9_5602=true := by decide +kernel
def bb9_5603 : Cover := (.four [6,4,3,3,3,2,2,2,1,1,1])
theorem cbb9_5603 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 10 1) 9 2) 2 4) (upperCut (fun _=>tri 9) 2 4) bb9_5603=true := by decide +kernel
def bb9_5606 : Cover := (.fork 10 0 (.four [12,4,4,3,3,2]) (.four [6,4,3,3,3,2,2,2,1,1,1]))
theorem cbb9_5606 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) (upperCut (upperCut (fun _=>tri 9) 0 13) 2 5) bb9_5606=true := by decide +kernel
def bb9_5610 : Cover := (.fork 2 6 (.fork 10 0 (.four [13,7,2,2,2,2]) (.four [13,2,2,2,2,2,2,1,1,1])) (.four [13,3,2,2,2,2,2,1,1]))
theorem cbb9_5610 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) 2 6) (upperCut (upperCut (fun _=>tri 9) 0 13) 5 2) bb9_5610=true := by decide +kernel
def bb9_5615 : Cover := (.four [9,4,3,3,3,2,2,1,1])
theorem cbb9_5615 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) 2 6) 5 3) (upperCut (fun _=>tri 9) 0 13) bb9_5615=true := by decide +kernel
def bb9_5618 : Cover := (.fork 2 5 (.fork 10 0 (.four [13,4,3,3,3,2]) (.four [10,3,3,3,2,2,2,1,1,1])) (.four [9,4,3,3,3,2,2,1,1]))
theorem cbb9_5618 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) 0 14) (upperCut (upperCut (fun _=>tri 9) 1 7) 0 14) bb9_5618=true := by decide +kernel
def bb9_5623 : Cover := (.four [9,4,3,3,3,2,2,1,1])
theorem cbb9_5623 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) 0 14) 0 15) (upperCut (fun _=>tri 9) 1 7) bb9_5623=true := by decide +kernel
def bb9_5624 : Cover := (.four [9,4,3,3,3,2,2,1,1])
theorem cbb9_5624 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 4 3) 2 5) 0 14) 1 8) (fun _=>tri 9) bb9_5624=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
