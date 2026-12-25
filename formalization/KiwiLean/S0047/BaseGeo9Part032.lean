import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4517 : Cover := (.four [7,5,2,2,2,2,2,2,1,1,1,1])
theorem cbb9_4517 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 1 8) 11 1) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 3 5) bb9_4517=true := by decide +kernel
def bb9_4520 : Cover := (.fork 10 0 (.four [8,7,6,5,1,1]) (.fork 12 0 (.four [8,7,6,3,1,1,1,1]) (.four [7,7,3,2,1,1,1,1,1,1,1,1,1])))
theorem cbb9_4520 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 4 4) 8 1) bb9_4520=true := by decide +kernel
def bb9_4527 : Cover := (.fork 12 0 (.four [7,7,4,2,2,2,2,2]) (.four [7,5,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_4527 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 4 4) 1 7) 0 8) bb9_4527=true := by decide +kernel
def bb9_4530 : Cover := (.fork 9 1 (.fork 0 9 (.four [9,7,3,2,2,1,1,1,1,1]) (.four [10,7,3,2,2,1,1,1,1])) (.four [9,7,2,2,2,2,2,1,1]))
theorem cbb9_4530 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) 8 2) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 4 4) 1 7) bb9_4530=true := by decide +kernel
def bb9_4535 : Cover := (.fork 4 3 (.fork 10 0 (.four [8,8,6,2,2,2]) (.four [8,7,2,2,2,2,2,1,1,1])) (.four [8,8,2,2,2,2,2,1,1]))
theorem cbb9_4535 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) 8 2) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 4 4) bb9_4535=true := by decide +kernel
def bb9_4541 : Cover := (.fork 10 0 (.four [7,7,6,4,2,2]) (.four [7,7,2,2,2,2,2,1,1,1,1]))
theorem cbb9_4541 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) 4 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) 0 8) bb9_4541=true := by decide +kernel
def bb9_4544 : Cover := (.fork 5 3 (.fork 9 0 (.four [9,7,6,4,2]) (.four [9,7,3,2,2,2,1,1,1])) (.four [9,7,4,2,2,2,1,1]))
theorem cbb9_4544 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 5 3) 3 6) 4 5) 0 9) (upperCut (upperCut (fun _=>tri 9) 0 10) 6 2) bb9_4544=true := by decide +kernel
def bb9_4557 : Cover := (.fork 4 4 (.four [7,5,4,2,1,1,1,1,1,1,1,1,1,1]) (.four [7,6,5,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4557 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) 0 7) 3 5) 2 5) bb9_4557=true := by decide +kernel
def bb9_4560 : Cover := (.fork 4 4 (.four [7,6,4,2,1,1,1,1,1,1,1,1,1]) (.four [7,7,5,2,1,1,1,1,1,1,1]))
theorem cbb9_4560 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) 0 7) 3 5) bb9_4560=true := by decide +kernel
def bb9_4564 : Cover := (.fork 4 4 (.four [7,7,4,2,1,1,1,1,1,1,1,1]) (.four [7,7,6,2,1,1,1,1,1,1]))
theorem cbb9_4564 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) 0 7) 4 5) bb9_4564=true := by decide +kernel
def bb9_4567 : Cover := (.fork 6 3 (.four [7,7,6,3,1,1,1,1,1]) (.four [7,7,6,5,1,1,1]))
theorem cbb9_4567 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 3 6) 4 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) 0 7) bb9_4567=true := by decide +kernel
def bb9_4572 : Cover := (.fork 4 4 (.four [8,5,4,2,1,1,1,1,1,1,1,1,1]) (.four [8,6,5,2,1,1,1,1,1,1,1]))
theorem cbb9_4572 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) 3 5) 2 5) bb9_4572=true := by decide +kernel
def bb9_4575 : Cover := (.fork 4 4 (.four [8,6,4,2,1,1,1,1,1,1,1,1]) (.four [8,7,5,2,1,1,1,1,1,1]))
theorem cbb9_4575 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 0 8) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) 3 5) bb9_4575=true := by decide +kernel
def bb9_4578 : Cover := (.fork 4 5 (.fork 4 4 (.four [8,7,4,2,1,1,1,1,1,1,1]) (.four [8,7,6,2,1,1,1,1,1])) (.four [8,7,6,3,1,1,1,1]))
theorem cbb9_4578 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 0 8) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 8) bb9_4578=true := by decide +kernel
def bb9_4584 : Cover := (.fork 11 0 (.four [9,7,5,4,1,1,1]) (.four [9,5,4,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4584 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) 0 9) bb9_4584=true := by decide +kernel
def bb9_4587 : Cover := (.fork 10 0 (.four [10,7,5,4,1,1]) (.four [10,5,4,2,1,1,1,1,1,1,1]))
theorem cbb9_4587 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 1 7) bb9_4587=true := by decide +kernel
def bb9_4591 : Cover := (.four [8,8,5,5,1,1])
theorem cbb9_4591 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 10 0) bb9_4591=true := by decide +kernel
def bb9_4593 : Cover := (.fork 5 3 (.fork 0 9 (.four [8,7,3,2,1,1,1,1,1,1,1,1]) (.four [10,7,3,2,1,1,1,1,1,1])) (.four [8,8,4,2,1,1,1,1,1,1]))
theorem cbb9_4593 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 1 8) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) 2 5) bb9_4593=true := by decide +kernel
def bb9_4598 : Cover := (.four [8,7,4,2,1,1,1,1,1,1,1])
theorem cbb9_4598 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 1 8) 10 1) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 2 6) bb9_4598=true := by decide +kernel
def bb9_4601 : Cover := (.four [8,7,7,5,1])
theorem cbb9_4601 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 4 4) 9 0) bb9_4601=true := by decide +kernel
def bb9_4603 : Cover := (.fork 11 0 (.four [8,7,7,3,1,1,1]) (.four [7,7,4,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4603 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 2 7) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 4 4) 3 5) bb9_4603=true := by decide +kernel
def bb9_4607 : Cover := (.fork 3 6 (.fork 1 7 (.four [7,7,5,2,1,1,1,1,1,1,1]) (.four [8,8,5,2,1,1,1,1,1])) (.four [7,7,6,2,1,1,1,1,1,1]))
theorem cbb9_4607 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 2 7) 9 1) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 4 4) 0 8) bb9_4607=true := by decide +kernel
def bb9_4612 : Cover := (.four [9,7,5,2,1,1,1,1,1])
theorem cbb9_4612 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 2 7) 9 1) 3 6) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) 4 4) bb9_4612=true := by decide +kernel
def bb9_4613 : Cover := (.fork 1 7 (.fork 9 0 (.four [7,7,7,5,2]) (.four [7,7,6,2,1,1,1,1,1,1])) (.four [8,8,6,2,1,1,1,1]))
theorem cbb9_4613 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 2 7) 4 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) bb9_4613=true := by decide +kernel
def bb9_4621 : Cover := (.fork 12 0 (.four [7,7,4,2,2,2,2,2]) (.four [6,3,3,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_4621 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 5 3) 2 6) bb9_4621=true := by decide +kernel
def bb9_4627 : Cover := (.fork 4 4 (.four [7,7,4,2,2,1,1,1,1,1,1]) (.four [7,7,6,2,2,1,1,1,1]))
theorem cbb9_4627 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 5 3) 9 1) 1 7) 0 7) bb9_4627=true := by decide +kernel
def bb9_4630 : Cover := (.fork 4 4 (.four [8,7,4,2,2,1,1,1,1,1]) (.four [8,7,6,2,2,1,1,1]))
theorem cbb9_4630 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 2 7) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 5 3) 9 1) 1 7) bb9_4630=true := by decide +kernel
def bb9_4633 : Cover := (.four [8,8,4,2,2,1,1,1,1])
theorem cbb9_4633 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 2 7) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 5 3) 9 1) bb9_4633=true := by decide +kernel
def bb9_4634 : Cover := (.four [7,6,3,2,2,2,2,2,1,1])
theorem cbb9_4634 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 2 7) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 5 3) bb9_4634=true := by decide +kernel
def bb9_4638 : Cover := (.fork 2 6 (.fork 3 5 (.four [7,7,4,2,2,1,1,1,1,1,1]) (.four [7,7,6,2,2,1,1,1,1])) (.four [7,7,6,2,2,1,1,1,1]))
theorem cbb9_4638 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 0 7) 6 3) 9 1) bb9_4638=true := by decide +kernel
def bb9_4643 : Cover := (.four [7,6,3,2,2,2,2,2,1,1])
theorem cbb9_4643 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 5 4) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 0 7) 6 3) bb9_4643=true := by decide +kernel
def bb9_4644 : Cover := (.fork 10 0 (.four [7,7,5,5,2,2]) (.four [7,5,5,2,2,2,2,1,1,1]))
theorem cbb9_4644 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 5 4) 6 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 0 7) bb9_4644=true := by decide +kernel
def bb9_4647 : Cover := (.fork 10 0 (.four [8,7,5,4,2,2]) (.four [8,5,4,2,2,2,2,1,1,1]))
theorem cbb9_4647 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 5 4) 0 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) bb9_4647=true := by decide +kernel
def bb9_4654 : Cover := (.fork 2 6 (.fork 3 5 (.four [9,6,3,2,2,1,1,1,1,1,1]) (.four [9,7,4,2,2,1,1,1,1])) (.four [9,7,4,2,2,1,1,1,1]))
theorem cbb9_4654 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 1 7) 5 3) 9 1) 0 9) bb9_4654=true := by decide +kernel
def bb9_4659 : Cover := (.fork 3 5 (.four [10,6,3,2,2,1,1,1,1,1]) (.four [10,7,4,2,2,1,1,1]))
theorem cbb9_4659 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 1 7) 5 3) 9 1) bb9_4659=true := by decide +kernel
def bb9_4662 : Cover := (.four [9,4,3,2,2,2,2,2,1,1])
theorem cbb9_4662 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 0 9) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 1 7) 5 3) bb9_4662=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
