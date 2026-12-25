import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3645 : Cover := (.fork 12 1 (.four [5,3,3,3,3,3,3,3,1,1]) (.fork 0 8 (.kernel 3 [8,3,3,3,3,3,3,3,3,3,3,2,2,1] [8,5,3,3,3,3,3,3,3,3,3,3,3,2]) (.four [3,3,3,3,3,3,3,3,2,2])))
theorem cbb9_3645 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) 10 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 14 0) bb9_3645=true := by decide +kernel
def bb9_3651 : Cover := (.kernel 3 [8,3,3,3,3,3,3,3,3,3,3,1,1,1,1] [8,6,3,3,3,3,3,3,3,3,3,3,2,2,1,1])
theorem cbb9_3651 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) 10 3) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 0 8) bb9_3651=true := by decide +kernel
def bb9_3653 : Cover := (.four [5,3,3,3,3,3,3,1,1,1,1,1])
theorem cbb9_3653 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) 10 3) 14 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 11 1) bb9_3653=true := by decide +kernel
def bb9_3655 : Cover := (.fork 1 3 (.fork 11 2 (.four [3,3,3,3,3,3,3,2,2,1,1,1]) (.four [4,3,3,3,3,3,3,3,1,1,1])) (.four [5,3,3,3,3,3,3,2,1,1,1]))
theorem cbb9_3655 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) 10 3) 14 1) 0 9) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) 0 9) bb9_3655=true := by decide +kernel
def bb9_3660 : Cover := (.four [5,3,3,3,3,3,3,2,1,1,1])
theorem cbb9_3660 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 9 3) 0 8) 10 3) 14 1) 0 9) 11 2) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 2 3) bb9_3660=true := by decide +kernel
def bb9_3663 : Cover := (.four [5,3,3,3,3,3,3,1,1,1,1,1])
theorem cbb9_3663 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 12 1) 11 1) bb9_3663=true := by decide +kernel
def bb9_3665 : Cover := (.fork 0 8 (.kernel 3 [5,4,4,3,3,3,3,3,2,2,2,2,1,1] [8,6,4,3,3,3,3,3,3,3,3,3,1,1,1,1]) (.four [4,3,3,3,3,3,3,2,1,1,1,1]))
theorem cbb9_3665 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 12 1) 2 4) bb9_3665=true := by decide +kernel
def bb9_3668 : Cover := (.fork 0 7 (.kernel 3 [5,5,5,3,3,3,3,2,2,2,2,2,1,1] [7,6,6,3,3,3,3,3,3,3,3,3,1,1,1,1]) (.four [5,3,3,3,3,3,2,2,1,1,1,1]))
theorem cbb9_3668 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 11 2) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 12 1) bb9_3668=true := by decide +kernel
def bb9_3672 : Cover := (.four [3,3,3,3,2,2,2,2,2,2,2,2])
theorem cbb9_3672 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 12 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 8 2) bb9_3672=true := by decide +kernel
def bb9_3674 : Cover := (.fork 0 6 (.kernel 3 [4,4,4,3,3,3,3,3,3,2,2,2,2,1] [6,6,6,3,3,3,3,3,3,3,3,3,3,1,1,1]) (.fork 0 7 (.kernel 3 [7,4,4,3,3,3,3,3,3,2,2,2,2,1] [7,6,5,3,3,3,3,3,3,3,3,3,2,1,1,1]) (.four [3,3,3,3,3,3,3,2,2,1,1,1])))
theorem cbb9_3674 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 12 2) 8 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 13 1) bb9_3674=true := by decide +kernel
def bb9_3681 : Cover := (.kernel 3 [4,4,4,3,3,3,3,3,3,2,2,2,2,2] [5,4,4,3,3,3,3,3,3,3,3,3,3,3,2,2])
theorem cbb9_3681 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 12 2) 8 3) 13 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 1 4) 0 5) bb9_3681=true := by decide +kernel
def bb9_3682 : Cover := (.fork 0 6 (.kernel 3 [6,4,4,3,3,3,3,3,3,2,2,2,2,2] [6,4,4,3,3,3,3,3,3,3,3,3,2,2,2,1]) (.fork 0 7 (.kernel 3 [7,4,4,3,3,3,3,3,3,2,2,2,2,2] [7,4,4,3,3,3,3,3,3,3,3,2,2,2,2,1]) (.four [4,3,3,3,3,3,2,2,2,2,1])))
theorem cbb9_3682 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 12 2) 8 3) 13 2) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) 1 4) bb9_3682=true := by decide +kernel
def bb9_3687 : Cover := (.kernel 3 [5,5,4,3,3,3,3,3,3,2,2,2,2,2] [8,6,5,3,3,3,3,3,3,3,3,3,2,2,2,1])
theorem cbb9_3687 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 2 4) 12 2) 8 3) 13 2) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 16 0) bb9_3687=true := by decide +kernel
def bb9_3690 : Cover := (.kernel 2 [3,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1] [6,6,6,3,3,3,3,3,3,3,3,3,3,3,2,2,2,2])
theorem cbb9_3690 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 0 6) bb9_3690=true := by decide +kernel
def bb9_3693 : Cover := (.kernel 2 [7,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1] [8,4,4,3,3,3,3,3,3,3,3,3,2,2,2,2,2,1])
theorem cbb9_3693 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) 0 8) bb9_3693=true := by decide +kernel
def bb9_3698 : Cover := (.fork 8 2 (.four [3,3,3,3,2,2,2,2,2,2,2,1,1]) (.fork 9 2 (.four [4,3,3,3,3,2,2,2,2,1,1,1,1]) (.four [3,3,3,3,3,3,3,2,1,1,1,1,1])))
theorem cbb9_3698 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) 1 3) 17 0) 0 10) 0 9) bb9_3698=true := by decide +kernel
def bb9_3703 : Cover := (.fork 8 2 (.four [4,3,3,3,2,2,2,2,2,2,1,1,1]) (.four [4,3,3,3,3,3,2,2,1,1,1,1,1]))
theorem cbb9_3703 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) 1 3) 17 0) 0 10) bb9_3703=true := by decide +kernel
def bb9_3706 : Cover := (.four [4,3,3,3,3,2,2,2,2,1,1,1,1])
theorem cbb9_3706 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) 1 3) 17 0) bb9_3706=true := by decide +kernel
def bb9_3707 : Cover := (.fork 0 9 (.fork 8 2 (.four [3,3,3,3,2,2,2,2,2,2,1,1,1,1]) (.four [3,3,3,3,3,3,2,2,1,1,1,1,1,1])) (.four [3,3,3,3,3,2,2,2,2,1,1,1,1,1]))
theorem cbb9_3707 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) 1 3) bb9_3707=true := by decide +kernel
def bb9_3713 : Cover := (.fork 2 3 (.fork 8 2 (.four [3,3,3,3,2,2,2,2,2,2,1,1,1,1]) (.four [3,3,3,3,3,3,2,2,1,1,1,1,1,1])) (.four [3,3,3,3,3,2,2,2,2,1,1,1,1,1]))
theorem cbb9_3713 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) 0 9) bb9_3713=true := by decide +kernel
def bb9_3718 : Cover := (.four [3,3,3,3,3,2,2,2,2,1,1,1,1,1])
theorem cbb9_3718 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 0 9) 1 4) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 1 4) bb9_3718=true := by decide +kernel
def bb9_3720 : Cover := (.fork 0 7 (.kernel 2 [7,5,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1] [7,6,3,3,3,3,3,3,3,3,3,2,2,2,2,1,1,1]) (.fork 0 8 (.kernel 2 [8,5,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1] [8,6,3,3,3,3,3,3,3,3,2,2,2,2,1,1,1,1]) (.four [3,3,3,3,3,2,2,2,2,1,1,1,1,1])))
theorem cbb9_3720 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) 2 3) bb9_3720=true := by decide +kernel
def bb9_3725 : Cover := (.fork 0 7 (.kernel 2 [7,5,4,3,3,3,3,2,2,2,2,1,1,1,1,1,1] [7,6,6,3,3,3,3,3,3,3,2,2,2,2,1,1,1,1]) (.four [3,3,3,3,3,2,2,2,2,1,1,1,1,1]))
theorem cbb9_3725 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 0 7) 1 5) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 18 0) bb9_3725=true := by decide +kernel
def bb9_3729 : Cover := (.kernel 2 [3,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1] [5,5,5,3,3,3,3,3,3,3,3,3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_3729 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 0 5) bb9_3729=true := by decide +kernel
def bb9_3732 : Cover := (.kernel 2 [6,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1] [6,6,5,3,3,3,3,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_3732 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 7 2) 0 6) bb9_3732=true := by decide +kernel
def bb9_3734 : Cover := (.kernel 2 [7,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1] [7,6,5,3,3,3,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_3734 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 7 2) 0 7) bb9_3734=true := by decide +kernel
def bb9_3736 : Cover := (.kernel 2 [8,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1] [8,6,4,3,3,3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_3736 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 0 7) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 7 2) 0 8) bb9_3736=true := by decide +kernel
def bb9_3738 : Cover := (.fork 0 9 (.fork 11 1 (.four [4,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [3,3,3,2,2,2,2,2,2,1,1,1,1,1,1,1])) (.four [4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_3738 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 0 7) 0 8) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 7 2) 1 3) bb9_3738=true := by decide +kernel
def bb9_3743 : Cover := (.four [4,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_3743 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 0 7) 0 8) 0 9) 1 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 7 2) bb9_3743=true := by decide +kernel
def bb9_3745 : Cover := (.kernel 2 [6,3,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1] [6,6,5,3,3,3,3,3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_3745 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 0 6) bb9_3745=true := by decide +kernel
def bb9_3748 : Cover := (.kernel 2 [7,3,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1] [7,3,3,3,3,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_3748 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 7 3) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 1 3) 0 7) bb9_3748=true := by decide +kernel
def bb9_3750 : Cover := (.kernel 2 [8,3,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1] [8,3,3,3,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_3750 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 7 3) 0 7) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 1 3) 0 8) bb9_3750=true := by decide +kernel
def bb9_3751 : Cover := (.fork 0 9 (.fork 8 2 (.four [3,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [4,3,3,3,3,2,2,1,1,1,1,1,1,1,1])) (.four [5,3,3,3,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_3751 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 7 3) 0 7) 0 8) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) 1 3) bb9_3751=true := by decide +kernel
def bb9_3756 : Cover := (.fork 0 7 (.kernel 2 [7,4,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1] [7,6,4,3,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1]) (.fork 0 8 (.kernel 2 [8,4,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1] [8,5,4,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1]) (.four [5,3,3,3,2,2,2,1,1,1,1,1,1,1,1])))
theorem cbb9_3756 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 16 1) 18 1) 0 6) 7 3) 0 7) 1 4) (upperCut (upperCut (fun _=>tri 9) 1 6) 3 3) bb9_3756=true := by decide +kernel
def bb9_3763 : Cover := (.fork 5 3 (.kernel 3 [4,4,4,4,3,3,3,2,2,2,2,1,1,1] [6,6,6,6,5,3,3,3,3,3,3,3,3,2,2]) (.kernel 3 [4,4,4,4,4,4,3,2,2,2,2,1,1,1] [6,6,6,5,5,5,4,4,4,4,3,3,2,2,2]))
theorem cbb9_3763 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) 0 6) bb9_3763=true := by decide +kernel
def bb9_3768 : Cover := (.fork 0 8 (.kernel 3 [7,4,4,4,3,3,3,2,2,2,2,1,1,1] [8,6,4,4,4,4,4,4,3,3,3,1,1,1,1]) (.four [4,4,4,3,3,3,3,1,1,1,1]))
theorem cbb9_3768 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) 11 1) 2 4) bb9_3768=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
