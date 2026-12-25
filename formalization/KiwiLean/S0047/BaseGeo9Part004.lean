import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0574 : Cover := (.fork 2 5 (.four [15,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [15,4,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0574 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 1 6) 6 1) 5 2) 5 1) bb9_0574=true := by decide +kernel
def bb9_0577 : Cover := (.fork 2 5 (.four [15,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [15,5,1,1,1,1,1,1,1,1]))
theorem cbb9_0577 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) 4 4) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 1 6) 6 1) 5 2) bb9_0577=true := by decide +kernel
def bb9_0580 : Cover := (.fork 3 4 (.fork 1 5 (.four [13,4,1,1,1,1,1,1,1,1,1,1,1]) (.four [15,4,1,1,1,1,1,1,1,1,1])) (.four [15,5,1,1,1,1,1,1,1,1]))
theorem cbb9_0580 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) 4 4) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 1 6) 6 1) bb9_0580=true := by decide +kernel
def bb9_0585 : Cover := (.fork 12 0 (.four [15,4,4,1,1,1,1,1]) (.four [10,4,4,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0585 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) 4 4) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 1 6) bb9_0585=true := by decide +kernel
def bb9_0588 : Cover := (.fork 13 0 (.four [15,4,3,1,1,1,1,1,1]) (.four [12,3,3,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0588 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) bb9_0588=true := by decide +kernel
def bb9_0594 : Cover := (.fork 0 16 (.four [14,4,4,1,1,1,1,1,1]) (.fork 1 6 (.four [14,4,4,1,1,1,1,1,1]) (.four [15,4,3,1,1,1,1,1,1])))
theorem cbb9_0594 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 19) 13 0) 0 17) bb9_0594=true := by decide +kernel
def bb9_0599 : Cover := (.four [15,4,3,1,1,1,1,1,1])
theorem cbb9_0599 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 19) 13 0) bb9_0599=true := by decide +kernel
def bb9_0602 : Cover := (.fork 1 4 (.fork 3 3 (.four [12,3,3,1,1,1,1,1,1,1,1,1,1]) (.four [11,4,3,1,1,1,1,1,1,1,1,1,1])) (.four [11,4,3,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0602 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 19) 2 4) 1 5) bb9_0602=true := by decide +kernel
def bb9_0607 : Cover := (.fork 0 17 (.four [12,3,3,1,1,1,1,1,1,1,1,1,1]) (.four [13,3,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0607 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 13 1) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 19) 2 4) bb9_0607=true := by decide +kernel
def bb9_0610 : Cover := (.four [12,3,3,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_0610 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 13 1) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 19) bb9_0610=true := by decide +kernel
def bb9_0614 : Cover := (.four [20,1,1,1,1,1,1,1,1])
theorem cbb9_0614 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) 5 1) bb9_0614=true := by decide +kernel
def bb9_0617 : Cover := (.four [16,3,3,1,1,1,1,1,1])
theorem cbb9_0617 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) 0 23) 1 5) bb9_0617=true := by decide +kernel
def bb9_0618 : Cover := (.fork 1 6 (.fork 0 21 (.four [16,3,3,1,1,1,1,1,1]) (.four [17,3,2,1,1,1,1,1,1])) (.four [17,3,2,1,1,1,1,1,1]))
theorem cbb9_0618 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 5 2) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) 0 23) bb9_0618=true := by decide +kernel
def bb9_0624 : Cover := (.fork 0 25 (.four [19,3,2,1,1,1,1]) (.four [20,2,2,1,1,1,1]))
theorem cbb9_0624 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 5 2) 0 24) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) 11 0) bb9_0624=true := by decide +kernel
def bb9_0628 : Cover := (.fork 6 1 (.fork 0 26 (.four [18,3,1,1,1,1,1,1,1]) (.four [19,2,1,1,1,1,1,1,1])) (.four [18,2,2,1,1,1,1,1,1]))
theorem cbb9_0628 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 5 2) 0 24) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) 1 3) bb9_0628=true := by decide +kernel
def bb9_0633 : Cover := (.four [18,2,2,1,1,1,1,1,1])
theorem cbb9_0633 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 5 2) 0 24) 11 1) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) bb9_0633=true := by decide +kernel
def bb9_0638 : Cover := (.four [19,1,1,1,1,1,1,1,1,1])
theorem cbb9_0638 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) 15 0) 14 0) 5 1) bb9_0638=true := by decide +kernel
def bb9_0640 : Cover := (.fork 0 23 (.four [17,3,1,1,1,1,1,1,1,1]) (.four [18,2,1,1,1,1,1,1,1,1]))
theorem cbb9_0640 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) 15 0) 14 0) 6 1) bb9_0640=true := by decide +kernel
def bb9_0643 : Cover := (.fork 0 22 (.four [15,3,3,1,1,1,1,1,1,1]) (.four [17,2,2,1,1,1,1,1,1,1]))
theorem cbb9_0643 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) 15 0) 14 0) bb9_0643=true := by decide +kernel
def bb9_0646 : Cover := (.fork 0 24 (.four [15,3,2,1,1,1,1,1,1,1,1]) (.fork 0 26 (.four [16,2,2,1,1,1,1,1,1,1,1]) (.four [18,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_0646 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) 15 0) bb9_0646=true := by decide +kernel
def bb9_0652 : Cover := (.fork 0 23 (.four [14,3,2,1,1,1,1,1,1,1,1,1]) (.fork 0 25 (.four [15,2,2,1,1,1,1,1,1,1,1,1]) (.four [17,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_0652 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) 16 0) bb9_0652=true := by decide +kernel
def bb9_0657 : Cover := (.fork 2 2 (.fork 0 24 (.four [14,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [16,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [14,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0657 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) 15 1) 16 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) bb9_0657=true := by decide +kernel
def bb9_0662 : Cover := (.fork 4 1 (.four [16,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,3,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0662 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) bb9_0662=true := by decide +kernel
def bb9_0666 : Cover := (.fork 12 0 (.four [16,4,3,1,1,1,1,1]) (.four [13,3,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0666 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 1 5) bb9_0666=true := by decide +kernel
def bb9_0673 : Cover := (.fork 0 23 (.four [16,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [19,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0673 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) 1 6) 4 1) 3 1) bb9_0673=true := by decide +kernel
def bb9_0676 : Cover := (.fork 0 22 (.four [16,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [19,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0676 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 3 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) 1 6) 4 1) bb9_0676=true := by decide +kernel
def bb9_0679 : Cover := (.fork 0 21 (.fork 0 20 (.four [15,2,2,1,1,1,1,1,1,1,1,1]) (.four [16,2,2,1,1,1,1,1,1,1,1])) (.four [17,2,2,1,1,1,1,1,1,1]))
theorem cbb9_0679 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) 1 6) bb9_0679=true := by decide +kernel
def bb9_0686 : Cover := (.fork 2 5 (.fork 2 4 (.four [14,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [15,2,2,1,1,1,1,1,1,1,1,1])) (.four [16,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_0686 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) 0 21) 0 20) bb9_0686=true := by decide +kernel
def bb9_0691 : Cover := (.fork 4 1 (.four [17,1,1,1,1,1,1,1,1,1,1,1]) (.four [17,2,2,1,1,1,1,1,1,1]))
theorem cbb9_0691 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 1 7) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) 0 21) bb9_0691=true := by decide +kernel
def bb9_0694 : Cover := (.four [16,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_0694 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 1 7) 0 22) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) bb9_0694=true := by decide +kernel
def bb9_0697 : Cover := (.fork 5 1 (.fork 0 21 (.four [17,1,1,1,1,1,1,1,1,1,1,1]) (.four [19,1,1,1,1,1,1,1,1,1])) (.four [16,3,2,1,1,1,1,1,1,1]))
theorem cbb9_0697 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 4) 3 3) bb9_0697=true := by decide +kernel
def bb9_0702 : Cover := (.four [15,3,2,1,1,1,1,1,1,1,1])
theorem cbb9_0702 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 3 3) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 4) bb9_0702=true := by decide +kernel
def bb9_0703 : Cover := (.four [15,3,2,1,1,1,1,1,1,1,1])
theorem cbb9_0703 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 3 3) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) bb9_0703=true := by decide +kernel
def bb9_0709 : Cover := (.kernel 2 [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [8,5,5,5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_0709 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) 0 8) bb9_0709=true := by decide +kernel
def bb9_0712 : Cover := (.fork 28 0 (.four [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0712 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) 5 1) 4 1) bb9_0712=true := by decide +kernel
def bb9_0715 : Cover := (.fork 27 0 (.four [6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_0715 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) 5 1) bb9_0715=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
