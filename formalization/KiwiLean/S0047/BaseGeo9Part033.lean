import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4663 : Cover := (.four [8,5,5,2,2,2,2,1,1])
theorem cbb9_4663 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 0 9) 5 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 1 7) bb9_4663=true := by decide +kernel
def bb9_4664 : Cover := (.fork 1 8 (.fork 10 0 (.four [9,8,5,2,2,2]) (.four [9,4,4,2,2,2,2,1,1,1])) (.four [9,5,4,2,2,2,2,1,1]))
theorem cbb9_4664 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 0 9) 1 8) (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) bb9_4664=true := by decide +kernel
def bb9_4672 : Cover := (.four [7,6,3,3,3,3,3])
theorem cbb9_4672 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 0 8) 11 0) bb9_4672=true := by decide +kernel
def bb9_4675 : Cover := (.fork 9 1 (.fork 2 6 (.four [7,4,3,3,3,1,1,1,1,1,1,1,1]) (.four [7,6,3,3,3,1,1,1,1,1,1])) (.four [6,3,3,3,3,3,2,2,1,1,1]))
theorem cbb9_4675 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 0 8) 0 7) 4 3) bb9_4675=true := by decide +kernel
def bb9_4680 : Cover := (.fork 12 0 (.four [7,5,3,3,3,3,2,2]) (.four [7,3,3,3,3,2,2,1,1,1,1,1]))
theorem cbb9_4680 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 11 1) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 0 8) 0 7) bb9_4680=true := by decide +kernel
def bb9_4683 : Cover := (.four [5,3,3,3,3,3,2,2,1,1,1,1])
theorem cbb9_4683 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 11 1) 0 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 0 8) bb9_4683=true := by decide +kernel
def bb9_4685 : Cover := (.fork 10 0 (.four [9,7,3,3,3,3]) (.four [7,3,3,3,3,3,2,1,1,1,1]))
theorem cbb9_4685 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 4 3) bb9_4685=true := by decide +kernel
def bb9_4691 : Cover := (.fork 3 5 (.fork 2 6 (.four [9,7,3,3,1,1,1,1,1,1]) (.four [9,7,5,3,1,1,1,1])) (.four [9,7,5,3,1,1,1,1]))
theorem cbb9_4691 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 8 1) 4 4) 0 9) bb9_4691=true := by decide +kernel
def bb9_4696 : Cover := (.fork 2 6 (.fork 1 8 (.four [10,7,3,3,1,1,1,1,1]) (.four [10,9,3,3,1,1,1])) (.four [10,7,5,3,1,1,1]))
theorem cbb9_4696 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) 4 4) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 8 1) 4 4) bb9_4696=true := by decide +kernel
def bb9_4702 : Cover := (.fork 0 9 (.fork 2 6 (.four [9,7,4,3,1,1,1,1,1]) (.four [9,7,6,3,1,1,1])) (.four [10,7,4,3,1,1,1,1]))
theorem cbb9_4702 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) 4 4) 4 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 8 1) 3 5) bb9_4702=true := by decide +kernel
def bb9_4707 : Cover := (.four [9,7,6,3,1,1,1])
theorem cbb9_4707 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) 4 4) 4 5) 3 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 8 1) bb9_4707=true := by decide +kernel
def bb9_4708 : Cover := (.four [9,3,3,3,3,3,2,1,1])
theorem cbb9_4708 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) 4 4) 8 2) (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) bb9_4708=true := by decide +kernel
def bb9_4710 : Cover := (.four [7,7,5,5,4])
theorem cbb9_4710 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 5 4) (upperCut (upperCut (fun _=>tri 9) 0 10) 9 0) bb9_4710=true := by decide +kernel
def bb9_4712 : Cover := (.four [7,5,5,4,4,3])
theorem cbb9_4712 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 5 4) 9 1) (upperCut (upperCut (fun _=>tri 9) 0 10) 10 0) bb9_4712=true := by decide +kernel
def bb9_4714 : Cover := (.fork 11 0 (.four [6,5,5,4,3,3,2]) (.fork 8 1 (.four [7,6,4,4,1,1,1,1,1,1,1]) (.four [5,5,4,4,3,2,2,1,1,1])))
theorem cbb9_4714 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 5 4) 9 1) 10 1) (upperCut (upperCut (fun _=>tri 9) 0 10) 0 7) bb9_4714=true := by decide +kernel
def bb9_4719 : Cover := (.four [5,5,4,4,3,2,2,1,1,1])
theorem cbb9_4719 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 5 4) 9 1) 10 1) 0 8) (upperCut (fun _=>tri 9) 0 10) bb9_4719=true := by decide +kernel
def bb9_4723 : Cover := (.four [11,7,2,2,2,2,2])
theorem cbb9_4723 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 10 0) bb9_4723=true := by decide +kernel
def bb9_4727 : Cover := (.four [11,7,2,2,1,1,1,1,1,1])
theorem cbb9_4727 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) 14 0) bb9_4727=true := by decide +kernel
def bb9_4729 : Cover := (.four [11,5,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_4729 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) 16 0) bb9_4729=true := by decide +kernel
def bb9_4733 : Cover := (.fork 2 3 (.four [7,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4733 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) 0 11) 2 4) 1 7) bb9_4733=true := by decide +kernel
def bb9_4736 : Cover := (.fork 2 3 (.four [8,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4736 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) 0 11) 2 4) bb9_4736=true := by decide +kernel
def bb9_4739 : Cover := (.four [10,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4739 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) 0 11) bb9_4739=true := by decide +kernel
def bb9_4742 : Cover := (.fork 1 7 (.fork 2 4 (.four [8,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,2,2,2,1,1,1,1,1,1,1,1,1,1,1])) (.four [9,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4742 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) 3 2) 0 12) bb9_4742=true := by decide +kernel
def bb9_4747 : Cover := (.four [9,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4747 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) 3 2) bb9_4747=true := by decide +kernel
def bb9_4748 : Cover := (.four [10,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4748 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) 0 12) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) bb9_4748=true := by decide +kernel
def bb9_4752 : Cover := (.fork 15 0 (.four [14,3,2,2,1,1,1,1,1,1,1]) (.four [10,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4752 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 15) 3 3) 0 14) bb9_4752=true := by decide +kernel
def bb9_4755 : Cover := (.fork 14 0 (.four [15,3,2,2,1,1,1,1,1,1]) (.four [11,2,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4755 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 15) 3 3) bb9_4755=true := by decide +kernel
def bb9_4760 : Cover := (.fork 1 7 (.fork 3 4 (.four [14,2,2,2,1,1,1,1,1,1,1,1]) (.four [14,4,2,2,1,1,1,1,1,1])) (.four [14,3,2,2,1,1,1,1,1,1,1]))
theorem cbb9_4760 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 15) 2 5) 0 14) bb9_4760=true := by decide +kernel
def bb9_4765 : Cover := (.four [15,2,2,2,1,1,1,1,1,1,1])
theorem cbb9_4765 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 3 4) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 15) 2 5) bb9_4765=true := by decide +kernel
def bb9_4766 : Cover := (.four [14,4,2,2,1,1,1,1,1,1])
theorem cbb9_4766 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 3 4) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 15) bb9_4766=true := by decide +kernel
def bb9_4769 : Cover := (.four [16,4,2,2,1,1,1,1])
theorem cbb9_4769 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 17) 12 0) bb9_4769=true := by decide +kernel
def bb9_4772 : Cover := (.fork 1 7 (.fork 2 4 (.four [12,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [15,2,2,2,1,1,1,1,1,1,1])) (.four [13,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4772 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 17) 3 2) 0 16) bb9_4772=true := by decide +kernel
def bb9_4777 : Cover := (.four [13,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb9_4777 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) 12 1) 0 17) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 17) 3 2) bb9_4777=true := by decide +kernel
def bb9_4778 : Cover := (.four [14,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_4778 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) 12 1) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 17) bb9_4778=true := by decide +kernel
def bb9_4780 : Cover := (.fork 0 19 (.fork 0 18 (.four [14,2,2,2,1,1,1,1,1,1,1,1]) (.four [15,2,2,2,1,1,1,1,1,1,1])) (.four [16,2,2,2,1,1,1,1,1,1]))
theorem cbb9_4780 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) 0 18) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 2 3) bb9_4780=true := by decide +kernel
def bb9_4785 : Cover := (.four [16,2,2,2,1,1,1,1,1,1])
theorem cbb9_4785 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) 0 18) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) bb9_4785=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
