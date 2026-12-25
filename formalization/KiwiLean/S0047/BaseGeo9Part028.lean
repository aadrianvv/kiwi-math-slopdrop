import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3933 : Cover := (.fork 10 1 (.four [10,7,2,2,2,2,1,1,1]) (.four [10,4,2,2,2,2,2,2,2]))
theorem cbb9_3933 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) 4 3) 3 3) bb9_3933=true := by decide +kernel
def bb9_3937 : Cover := (.fork 12 0 (.four [10,6,2,2,2,2,2,2]) (.fork 1 8 (.four [10,4,2,2,2,2,2,2,2]) (.four [10,6,2,2,2,2,2,1,1])))
theorem cbb9_3937 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) 4 3) 2 6) bb9_3937=true := by decide +kernel
def bb9_3942 : Cover := (.four [10,6,2,2,2,2,2,1,1])
theorem cbb9_3942 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) 3 4) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) 4 3) bb9_3942=true := by decide +kernel
def bb9_3944 : Cover := (.fork 9 1 (.fork 11 0 (.four [10,8,4,2,2,1,1]) (.four [10,7,3,2,2,1,1,1,1])) (.four [10,5,2,2,2,2,2,2,1]))
theorem cbb9_3944 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) 5 3) bb9_3944=true := by decide +kernel
def bb9_3950 : Cover := (.four [10,5,2,2,2,2,2,2,1])
theorem cbb9_3950 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) 1 8) bb9_3950=true := by decide +kernel
def bb9_3951 : Cover := (.fork 1 9 (.four [10,6,2,2,2,2,2,1,1]) (.fork 2 5 (.four [10,7,2,2,2,2,1,1,1]) (.four [10,10,2,2,2,1,1])))
theorem cbb9_3951 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 5 3) 4 4) 5 4) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 13 0) bb9_3951=true := by decide +kernel
def bb9_3960 : Cover := (.fork 5 2 (.four [10,2,2,2,2,2,2,2,2,2]) (.fork 1 7 (.four [8,4,2,2,2,2,2,2,2,2]) (.four [9,4,2,2,2,2,2,2,2,1])))
theorem cbb9_3960 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 1 8) 2 5) 2 4) bb9_3960=true := by decide +kernel
def bb9_3966 : Cover := (.fork 5 2 (.four [10,2,2,2,2,2,2,2,2,2]) (.four [10,4,2,2,2,2,2,2,1,1]))
theorem cbb9_3966 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 1 8) 2 5) 1 7) bb9_3966=true := by decide +kernel
def bb9_3969 : Cover := (.fork 3 3 (.four [9,3,2,2,2,2,2,2,2,2]) (.four [10,4,2,2,2,2,2,2,1,1]))
theorem cbb9_3969 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 2 5) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 1 8) 2 5) bb9_3969=true := by decide +kernel
def bb9_3972 : Cover := (.fork 3 3 (.fork 4 2 (.four [10,2,2,2,2,2,2,2,2,2]) (.four [10,4,2,2,2,2,2,2,1,1])) (.four [10,4,2,2,2,2,2,2,1,1]))
theorem cbb9_3972 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 1 8) bb9_3972=true := by decide +kernel
def bb9_3979 : Cover := (.fork 2 6 (.four [10,2,2,2,2,2,2,2,2,2]) (.four [10,5,2,2,2,2,2,1,1,1]))
theorem cbb9_3979 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 4 2) 1 9) bb9_3979=true := by decide +kernel
def bb9_3982 : Cover := (.fork 2 5 (.four [10,2,2,2,2,2,2,2,2,2]) (.four [10,5,2,2,2,2,2,1,1,1]))
theorem cbb9_3982 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 1 9) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 4 2) bb9_3982=true := by decide +kernel
def bb9_3986 : Cover := (.fork 1 9 (.fork 2 5 (.four [10,3,2,2,2,2,2,2,2,1]) (.four [10,6,2,2,2,2,1,1,1,1])) (.four [10,4,2,2,2,2,2,2,1,1]))
theorem cbb9_3986 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 1 9) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) 3 3) bb9_3986=true := by decide +kernel
def bb9_3991 : Cover := (.four [10,5,2,2,2,2,2,1,1,1])
theorem cbb9_3991 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 1 9) 4 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 14 0) bb9_3991=true := by decide +kernel
def bb9_3994 : Cover := (.fork 2 5 (.four [8,2,2,2,2,2,2,2,2,2,2]) (.fork 10 1 (.four [10,5,2,2,2,2,1,1,1,1,1]) (.four [10,2,2,2,2,2,2,2,2,1,1])))
theorem cbb9_3994 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 4 2) 1 8) bb9_3994=true := by decide +kernel
def bb9_4000 : Cover := (.fork 2 5 (.fork 3 2 (.four [8,2,2,2,2,2,2,2,2,2,2]) (.four [10,2,2,2,2,2,2,2,2,1,1])) (.four [10,4,2,2,2,2,2,1,1,1,1]))
theorem cbb9_4000 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 4 2) 1 9) bb9_4000=true := by decide +kernel
def bb9_4005 : Cover := (.fork 3 2 (.fork 2 4 (.four [9,2,2,2,2,2,2,2,2,2,1]) (.four [10,4,2,2,2,2,2,1,1,1,1])) (.four [10,3,2,2,2,2,2,2,1,1,1]))
theorem cbb9_4005 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) 1 9) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 4 2) bb9_4005=true := by decide +kernel
def bb9_4012 : Cover := (.fork 10 1 (.four [10,5,2,2,2,2,1,1,1,1,1]) (.four [9,2,2,2,2,2,2,2,2,2,1]))
theorem cbb9_4012 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 3 3) 5 2) bb9_4012=true := by decide +kernel
def bb9_4015 : Cover := (.fork 2 4 (.four [9,3,2,2,2,2,2,2,2,1,1]) (.four [10,4,2,2,2,2,2,1,1,1,1]))
theorem cbb9_4015 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) 4 3) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) 3 3) bb9_4015=true := by decide +kernel
def bb9_4018 : Cover := (.four [9,4,2,2,2,2,2,2,1,1,1])
theorem cbb9_4018 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 10) 13 1) 14 1) 4 3) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 15 0) bb9_4018=true := by decide +kernel
def bb9_4024 : Cover := (.kernel 2 [7,7,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] [8,7,4,4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4024 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 11 1) 0 8) bb9_4024=true := by decide +kernel
def bb9_4027 : Cover := (.fork 9 1 (.four [4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4027 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 11 1) 0 9) 2 3) bb9_4027=true := by decide +kernel
def bb9_4030 : Cover := (.fork 9 1 (.four [6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4030 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 0 9) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 11 1) 0 9) bb9_4030=true := by decide +kernel
def bb9_4034 : Cover := (.fork 9 1 (.four [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4034 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 11 1) 2 3) bb9_4034=true := by decide +kernel
def bb9_4037 : Cover := (.fork 9 1 (.four [7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4037 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 0 9) 0 10) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 11 1) bb9_4037=true := by decide +kernel
def bb9_4042 : Cover := (.kernel 2 [7,7,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1] [8,7,4,4,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4042 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 13 1) 0 8) bb9_4042=true := by decide +kernel
def bb9_4043 : Cover := (.fork 0 9 (.fork 2 3 (.four [4,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [6,2,2,2,2,2,2,2,2,1,1,1,1,1,1])) (.four [5,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1]))
theorem cbb9_4043 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 11 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) 13 1) bb9_4043=true := by decide +kernel
def bb9_4048 : Cover := (.fork 17 0 (.four [4,2,2,2,2,2,2,2,2,2,2,2,2]) (.fork 0 7 (.kernel 2 [7,7,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] [7,7,4,3,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]) (.four [2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1])))
theorem cbb9_4048 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 11 2) 13 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 4 2) bb9_4048=true := by decide +kernel
def bb9_4056 : Cover := (.kernel 2 [7,7,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1] [8,7,4,4,4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4056 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 5 2) 10 1) 0 8) bb9_4056=true := by decide +kernel
def bb9_4058 : Cover := (.fork 3 3 (.four [6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4058 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 5 2) 10 1) 0 9) bb9_4058=true := by decide +kernel
def bb9_4061 : Cover := (.fork 3 3 (.four [7,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,2,2,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4061 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 5 2) 10 1) bb9_4061=true := by decide +kernel
def bb9_4065 : Cover := (.fork 11 1 (.fork 0 8 (.kernel 2 [7,7,3,3,3,2,2,2,2,2,2,1,1,1,1,1,1] [8,7,4,4,4,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [8,2,2,2,2,2,2,1,1,1,1,1,1,1,1])) (.four [6,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4065 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 5 2) 12 1) bb9_4065=true := by decide +kernel
def bb9_4070 : Cover := (.fork 0 7 (.fork 2 3 (.four [3,2,2,2,2,2,2,2,2,2,2,2,1,1,1]) (.four [5,2,2,2,2,2,2,2,2,2,2,1,1,1])) (.four [5,2,2,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_4070 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 10 2) 12 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 5 2) bb9_4070=true := by decide +kernel
def bb9_4077 : Cover := (.fork 0 8 (.kernel 2 [7,7,3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1] [8,7,4,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4077 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 3 3) 10 1) bb9_4077=true := by decide +kernel
def bb9_4080 : Cover := (.fork 2 3 (.fork 12 1 (.four [5,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [4,3,2,2,2,2,2,2,2,2,2,1,1,1])) (.four [4,3,2,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb9_4080 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 5 3) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) 3 3) bb9_4080=true := by decide +kernel
def bb9_4085 : Cover := (.fork 9 1 (.fork 0 8 (.kernel 2 [7,7,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1] [8,7,4,4,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,4,2,2,2,1,1,1,1,1,1,1,1,1,1])) (.four [4,4,2,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb9_4085 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 4 3) 5 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 1 7) bb9_4085=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
