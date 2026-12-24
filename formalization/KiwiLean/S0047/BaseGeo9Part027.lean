import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3771 : Cover := (.fork 0 7 (.kernel 3 [7,5,5,4,3,3,3,2,2,2,2,1,1,1] [7,6,6,6,5,4,4,3,3,3,3,1,1,1,1]) (.four [5,4,4,3,3,3,2,1,1,1,1]))
theorem cbb9_3771 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) 11 1) bb9_3771=true := by decide +kernel
def bb9_3776 : Cover := (.fork 2 4 (.fork 0 8 (.kernel 3 [7,4,4,4,3,3,3,3,2,2,2,2,1,1] [8,6,4,4,3,3,3,3,3,3,3,3,1,1,1]) (.four [6,3,3,3,3,3,2,2,1,1,1])) (.four [6,3,3,3,3,3,2,2,1,1,1]))
theorem cbb9_3776 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) 11 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) 4 3) 12 1) bb9_3776=true := by decide +kernel
def bb9_3781 : Cover := (.fork 0 7 (.kernel 3 [7,4,4,4,3,3,3,2,2,2,2,2,2,1] [7,6,6,5,3,3,3,3,3,3,3,2,2,2,2]) (.four [3,3,3,3,3,3,2,2,2,2,2]))
theorem cbb9_3781 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) 11 2) 12 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) 4 3) bb9_3781=true := by decide +kernel
def bb9_3785 : Cover := (.fork 12 1 (.four [7,4,4,2,2,2,2,2,1,1,1]) (.four [4,4,4,2,2,2,2,2,2,2,2]))
theorem cbb9_3785 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) 11 2) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) 7 2) bb9_3785=true := by decide +kernel
def bb9_3789 : Cover := (.fork 0 7 (.kernel 3 [7,4,4,4,4,3,3,3,2,2,2,2,1,1] [7,4,4,4,4,4,4,4,3,3,3,2,2,2,1]) (.fork 0 8 (.kernel 3 [8,4,4,4,4,3,3,3,2,2,2,2,1,1] [8,4,4,4,4,4,4,3,3,3,2,2,2,2,1]) (.four [5,4,3,3,3,2,2,2,2,1,1])))
theorem cbb9_3789 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) 11 2) 4 4) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) 1 4) bb9_3789=true := by decide +kernel
def bb9_3794 : Cover := (.fork 0 7 (.kernel 3 [7,5,4,4,4,3,3,3,2,2,2,2,1,1] [7,6,5,5,4,4,4,3,3,3,2,2,2,2,1]) (.four [5,4,3,3,3,2,2,2,2,1,1]))
theorem cbb9_3794 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 0 7) 11 2) 4 4) 7 3) 1 5) (upperCut (upperCut (fun _=>tri 9) 1 6) 15 0) bb9_3794=true := by decide +kernel
def bb9_3799 : Cover := (.kernel 3 [4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1] [5,4,4,4,4,4,4,4,4,3,3,3,2,2,2,2,2,1,1,1,1,1,1])
theorem cbb9_3799 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) 0 5) bb9_3799=true := by decide +kernel
def bb9_3802 : Cover := (.fork 0 7 (.kernel 3 [6,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1] [7,4,4,4,3,3,3,2,2,2,2,2,2,2,2,2,1,1,1,1,1]) (.four [3,3,3,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb9_3802 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) 4 3) 7 2) bb9_3802=true := by decide +kernel
def bb9_3806 : Cover := (.fork 0 7 (.kernel 3 [6,4,4,4,3,3,3,3,2,2,2,1,1,1,1,1] [7,4,4,4,3,3,3,3,2,2,2,2,2,2,2,1,1,1,1,1]) (.four [4,3,3,3,2,2,2,2,2,1,1,1,1,1]))
theorem cbb9_3806 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 0 6) 7 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) 4 3) 8 2) bb9_3806=true := by decide +kernel
def bb9_3809 : Cover := (.fork 0 6 (.kernel 3 [6,4,4,4,3,3,3,3,3,2,2,1,1,1,1,1] [6,4,4,4,3,3,3,3,3,3,3,2,2,2,1,1,1,1,1]) (.fork 0 7 (.kernel 3 [7,4,4,4,3,3,3,3,3,2,2,1,1,1,1,1] [7,4,4,4,3,3,3,3,3,3,3,2,2,1,1,1,1,1]) (.four [4,3,3,3,3,3,2,2,1,1,1,1,1])))
theorem cbb9_3809 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 0 6) 7 3) 8 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) 4 3) bb9_3809=true := by decide +kernel
def bb9_3815 : Cover := (.kernel 3 [6,4,4,4,4,3,3,2,2,2,2,1,1,1,1,1] [6,4,4,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1])
theorem cbb9_3815 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 0 6) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) 0 6) bb9_3815=true := by decide +kernel
def bb9_3816 : Cover := (.fork 0 7 (.kernel 3 [7,4,4,4,4,3,3,2,2,2,2,1,1,1,1,1] [7,4,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1]) (.fork 0 8 (.kernel 3 [8,4,4,4,4,3,3,2,2,2,2,1,1,1,1,1] [8,4,4,4,4,4,4,3,3,2,2,2,2,1,1,1,1,1]) (.four [5,4,3,3,2,2,2,2,1,1,1,1,1])))
theorem cbb9_3816 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 0 6) 4 4) 0 7) (upperCut (upperCut (fun _=>tri 9) 1 6) 1 4) bb9_3816=true := by decide +kernel
def bb9_3824 : Cover := (.fork 0 6 (.kernel 3 [5,5,4,4,3,3,3,2,2,2,2,1,1,1,1,1] [6,6,4,4,3,3,3,2,2,2,2,2,2,2,2,2,1,1,1,1,1]) (.four [3,3,3,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb9_3824 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 4 3) 2 4) 7 2) bb9_3824=true := by decide +kernel
def bb9_3827 : Cover := (.fork 8 2 (.fork 0 6 (.kernel 3 [5,5,4,4,3,3,3,3,2,2,2,1,1,1,1,1] [6,6,4,4,3,3,3,3,2,2,2,2,2,2,2,1,1,1,1,1]) (.four [4,3,3,3,2,2,2,2,2,1,1,1,1,1])) (.kernel 3 [5,5,4,4,3,3,3,3,3,2,2,1,1,1,1,1] [8,6,4,4,3,3,3,3,3,3,3,2,2,2,1,1,1,1,1]))
theorem cbb9_3827 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 4 3) 2 4) bb9_3827=true := by decide +kernel
def bb9_3832 : Cover := (.fork 7 2 (.fork 11 1 (.four [5,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.kernel 3 [5,5,5,4,3,3,3,2,2,2,2,2,1,1,1,1] [8,6,6,5,3,3,3,2,2,2,2,2,2,2,2,1,1,1,1])) (.kernel 3 [5,5,5,4,3,3,3,3,2,2,2,1,1,1,1,1] [8,6,6,5,3,3,3,3,3,3,3,2,2,2,1,1,1,1,1]))
theorem cbb9_3832 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) 2 5) (upperCut (upperCut (fun _=>tri 9) 1 6) 4 3) bb9_3832=true := by decide +kernel
def bb9_3838 : Cover := (.kernel 3 [5,5,4,4,4,3,3,2,2,2,2,1,1,1,1,1] [5,5,5,5,5,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1])
theorem cbb9_3838 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) 4 4) (upperCut (upperCut (fun _=>tri 9) 1 6) 0 5) bb9_3838=true := by decide +kernel
def bb9_3840 : Cover := (.fork 0 6 (.kernel 3 [6,5,4,4,4,3,3,2,2,2,2,1,1,1,1,1] [6,6,4,4,4,4,4,3,3,3,2,2,2,2,1,1,1,1,1]) (.fork 0 7 (.kernel 3 [7,5,4,4,4,3,3,2,2,2,2,1,1,1,1,1] [7,6,4,4,4,4,4,3,3,2,2,2,2,1,1,1,1,1]) (.four [5,4,3,3,2,2,2,2,1,1,1,1,1])))
theorem cbb9_3840 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) 4 4) 0 6) (upperCut (upperCut (fun _=>tri 9) 1 6) 2 4) bb9_3840=true := by decide +kernel
def bb9_3845 : Cover := (.kernel 3 [6,5,5,4,4,3,3,2,2,2,2,1,1,1,1,1] [8,6,6,5,5,4,4,3,3,2,2,2,2,1,1,1,1,1])
theorem cbb9_3845 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 13 1) 10 2) 3 4) 15 1) 1 5) 4 4) 0 6) 2 5) (upperCut (fun _=>tri 9) 1 6) bb9_3845=true := by decide +kernel
def bb9_3854 : Cover := (.fork 2 5 (.four [7,5,2,2,2,2,2,2,2,2]) (.fork 12 1 (.four [8,6,2,2,2,2,2,2,1,1]) (.four [7,5,2,2,2,2,2,2,2,2])))
theorem cbb9_3854 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 2 6) 14 0) bb9_3854=true := by decide +kernel
def bb9_3860 : Cover := (.fork 13 1 (.four [8,4,2,2,2,2,2,2,2,1,1]) (.four [7,3,2,2,2,2,2,2,2,2,2]))
theorem cbb9_3860 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 2 6) 3 3) bb9_3860=true := by decide +kernel
def bb9_3864 : Cover := (.fork 12 1 (.four [7,6,2,2,2,2,2,2,1,1,1]) (.four [7,3,2,2,2,2,2,2,2,2,2]))
theorem cbb9_3864 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 14 1) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 2 6) 0 8) bb9_3864=true := by decide +kernel
def bb9_3867 : Cover := (.fork 10 1 (.four [9,6,2,2,2,2,1,1,1,1,1]) (.four [9,2,2,2,2,2,2,2,2,2,1]))
theorem cbb9_3867 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 14 1) 3 4) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 2 6) bb9_3867=true := by decide +kernel
def bb9_3871 : Cover := (.fork 11 1 (.four [7,7,2,2,2,2,2,1,1,1,1]) (.four [7,3,2,2,2,2,2,2,2,2,2]))
theorem cbb9_3871 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 2 7) bb9_3871=true := by decide +kernel
def bb9_3876 : Cover := (.fork 3 3 (.four [8,4,2,2,2,2,2,2,2,1,1]) (.four [8,5,2,2,2,2,2,2,1,1,1]))
theorem cbb9_3876 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 2 7) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 1 8) 0 8) bb9_3876=true := by decide +kernel
def bb9_3879 : Cover := (.fork 10 1 (.four [9,6,2,2,2,2,1,1,1,1,1]) (.four [9,3,2,2,2,2,2,2,2,1,1]))
theorem cbb9_3879 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 2 7) 2 8) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) 1 8) bb9_3879=true := by decide +kernel
def bb9_3882 : Cover := (.fork 2 8 (.four [9,4,2,2,2,2,2,2,1,1,1]) (.fork 9 1 (.four [9,7,2,2,2,1,1,1,1,1,1]) (.four [9,5,2,2,2,2,2,2,1,1])))
theorem cbb9_3882 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 2 7) 2 8) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 2) bb9_3882=true := by decide +kernel
def bb9_3889 : Cover := (.fork 11 1 (.four [8,6,2,2,2,2,2,1,1,1,1]) (.four [7,3,2,2,2,2,2,2,2,2,2]))
theorem cbb9_3889 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 4 3) 3 3) bb9_3889=true := by decide +kernel
def bb9_3893 : Cover := (.fork 11 1 (.four [8,6,2,2,2,2,2,1,1,1,1]) (.four [7,4,2,2,2,2,2,2,2,2,1]))
theorem cbb9_3893 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 4 3) 2 6) bb9_3893=true := by decide +kernel
def bb9_3897 : Cover := (.fork 1 7 (.four [7,5,2,2,2,2,2,2,2,1,1]) (.four [8,5,2,2,2,2,2,2,1,1,1]))
theorem cbb9_3897 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 3 4) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 4 3) 0 8) bb9_3897=true := by decide +kernel
def bb9_3900 : Cover := (.fork 9 1 (.four [9,7,2,2,2,1,1,1,1,1,1]) (.four [9,5,2,2,2,2,2,2,1,1]))
theorem cbb9_3900 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 3 4) 2 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 4 3) bb9_3900=true := by decide +kernel
def bb9_3905 : Cover := (.fork 2 6 (.four [8,7,2,2,2,2,1,1,1,1,1]) (.fork 2 7 (.four [7,7,3,2,2,2,1,1,1,1,1]) (.four [8,8,2,2,2,2,1,1,1,1])))
theorem cbb9_3905 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 3) 10 1) bb9_3905=true := by decide +kernel
def bb9_3910 : Cover := (.four [7,4,2,2,2,2,2,2,2,2,1])
theorem cbb9_3910 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 4 4) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 5 3) bb9_3910=true := by decide +kernel
def bb9_3912 : Cover := (.fork 10 1 (.four [7,7,3,2,2,2,1,1,1,1,1]) (.four [7,5,2,2,2,2,2,2,2,1,1]))
theorem cbb9_3912 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 0 8) bb9_3912=true := by decide +kernel
def bb9_3916 : Cover := (.fork 1 8 (.four [9,7,2,2,2,1,1,1,1,1,1]) (.fork 2 6 (.four [9,7,2,2,2,1,1,1,1,1,1]) (.four [9,9,3,2,2,1,1,1])))
theorem cbb9_3916 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 4 4) 5 4) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) 9 1) bb9_3916=true := by decide +kernel
def bb9_3921 : Cover := (.fork 10 1 (.fork 2 5 (.four [9,6,2,2,2,2,1,1,1,1,1]) (.four [9,7,3,2,2,2,1,1,1])) (.four [9,5,2,2,2,2,2,2,1,1]))
theorem cbb9_3921 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 5 3) 4 4) 5 4) 0 9) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 0 9) bb9_3921=true := by decide +kernel
def bb9_3928 : Cover := (.fork 10 1 (.four [10,7,2,2,2,2,1,1,1]) (.four [10,4,2,2,2,2,2,2,2]))
theorem cbb9_3928 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) 5 2) bb9_3928=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
