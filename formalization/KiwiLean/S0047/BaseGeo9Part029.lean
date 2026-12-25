import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4095 : Cover := (.fork 9 1 (.four [4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4095 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 3 2) 2 2) 11 1) 0 9) bb9_4095=true := by decide +kernel
def bb9_4098 : Cover := (.fork 9 1 (.four [6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4098 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 3 2) 2 2) 11 1) bb9_4098=true := by decide +kernel
def bb9_4101 : Cover := (.fork 13 1 (.fork 0 9 (.four [4,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [6,2,2,2,2,2,2,2,2,1,1,1,1,1,1])) (.four [3,2,2,2,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_4101 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 3 2) 2 2) bb9_4101=true := by decide +kernel
def bb9_4107 : Cover := (.fork 11 1 (.fork 9 1 (.four [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1])) (.four [2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_4107 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 3 2) 0 9) bb9_4107=true := by decide +kernel
def bb9_4112 : Cover := (.fork 10 1 (.four [6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb9_4112 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 3) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 3 2) bb9_4112=true := by decide +kernel
def bb9_4117 : Cover := (.fork 19 0 (.four [8,3,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4117 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 10 1) 0 9) bb9_4117=true := by decide +kernel
def bb9_4120 : Cover := (.fork 18 0 (.four [9,3,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4120 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 3 3) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) 10 1) bb9_4120=true := by decide +kernel
def bb9_4123 : Cover := (.fork 4 2 (.four [3,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1]) (.four [4,3,2,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb9_4123 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 3 3) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 2 3) bb9_4123=true := by decide +kernel
def bb9_4129 : Cover := (.fork 19 0 (.four [8,3,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4129 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 4 2) 10 1) 0 9) bb9_4129=true := by decide +kernel
def bb9_4132 : Cover := (.fork 18 0 (.four [10,2,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [7,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4132 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 4) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 4 2) 10 1) bb9_4132=true := by decide +kernel
def bb9_4135 : Cover := (.four [3,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1])
theorem cbb9_4135 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 4) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 4 2) bb9_4135=true := by decide +kernel
def bb9_4137 : Cover := (.fork 9 1 (.fork 0 9 (.four [7,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,3,2,2,2,1,1,1,1,1,1,1,1,1,1])) (.four [5,3,2,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb9_4137 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 4) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) 3 3) bb9_4137=true := by decide +kernel
def bb9_4142 : Cover := (.four [4,4,2,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_4142 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 1 8) 2 4) 4 3) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 4) bb9_4142=true := by decide +kernel
def bb9_4146 : Cover := (.four [7,6,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb9_4146 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 9 1) 18 0) bb9_4146=true := by decide +kernel
def bb9_4147 : Cover := (.fork 0 7 (.fork 20 0 (.four [7,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4147 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 18 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 9 1) bb9_4147=true := by decide +kernel
def bb9_4155 : Cover := (.fork 12 1 (.kernel 2 [7,7,5,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] [7,7,5,4,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [3,2,2,2,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_4155 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 0 7) 4 2) 2 5) bb9_4155=true := by decide +kernel
def bb9_4159 : Cover := (.fork 3 2 (.fork 12 1 (.kernel 2 [7,7,6,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] [7,7,6,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,2,2,2,2,2,1,1,1])) (.four [4,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb9_4159 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 0 7) 4 2) 2 6) bb9_4159=true := by decide +kernel
def bb9_4164 : Cover := (.four [4,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1])
theorem cbb9_4164 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 2 6) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 0 7) 4 2) bb9_4164=true := by decide +kernel
def bb9_4165 : Cover := (.fork 2 5 (.fork 5 2 (.four [4,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]) (.four [4,4,2,2,2,2,2,2,2,1,1,1,1,1,1])) (.four [5,3,2,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb9_4165 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 0 7) bb9_4165=true := by decide +kernel
def bb9_4173 : Cover := (.fork 3 2 (.fork 12 1 (.kernel 2 [8,7,5,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] [8,7,5,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,2,2,2,2,2,1,1,1])) (.four [4,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb9_4173 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 2 5) 4 2) 1 7) bb9_4173=true := by decide +kernel
def bb9_4178 : Cover := (.four [4,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1])
theorem cbb9_4178 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 0 8) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 2 5) 4 2) bb9_4178=true := by decide +kernel
def bb9_4179 : Cover := (.four [5,3,2,2,2,2,2,2,2,1,1,1,1,1,1])
theorem cbb9_4179 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 0 8) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) 2 5) bb9_4179=true := by decide +kernel
def bb9_4180 : Cover := (.fork 10 1 (.four [7,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,2,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb9_4180 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 9 2) 0 8) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 0 8) bb9_4180=true := by decide +kernel
def bb9_4187 : Cover := (.fork 10 1 (.four [6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,2,2,2,2,2,2,2,1,1,1,1,1]))
theorem cbb9_4187 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 5) 4 2) 0 9) 1 7) bb9_4187=true := by decide +kernel
def bb9_4191 : Cover := (.fork 3 2 (.fork 10 1 (.four [7,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,2,2,2,2,2,2,2,2,1,1,1,1,1])) (.four [6,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4191 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 5) 4 2) 0 9) 1 8) bb9_4191=true := by decide +kernel
def bb9_4196 : Cover := (.four [6,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_4196 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) 1 8) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 5) 4 2) 0 9) bb9_4196=true := by decide +kernel
def bb9_4197 : Cover := (.fork 9 1 (.fork 1 8 (.four [8,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,2,2,2,2,1,1,1,1,1,1,1,1,1,1])) (.four [6,2,2,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb9_4197 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 5) 4 2) bb9_4197=true := by decide +kernel
def bb9_4202 : Cover := (.four [4,4,2,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_4202 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 2 5) bb9_4202=true := by decide +kernel
def bb9_4205 : Cover := (.fork 9 1 (.fork 0 9 (.four [8,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1])) (.four [6,2,2,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb9_4205 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 1 7) 4 2) bb9_4205=true := by decide +kernel
def bb9_4210 : Cover := (.four [7,3,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_4210 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) 2 6) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) 1 7) bb9_4210=true := by decide +kernel
def bb9_4211 : Cover := (.four [5,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_4211 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 15 1) 2 5) 0 9) 2 6) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 6 2) bb9_4211=true := by decide +kernel
def bb9_4215 : Cover := (.fork 6 3 (.four [7,7,4,3,3,2,1,1]) (.four [7,6,4,4,4,1,1,1]))
theorem cbb9_4215 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) 9 1) 0 9) bb9_4215=true := by decide +kernel
def bb9_4218 : Cover := (.fork 5 3 (.four [10,6,3,3,3,1,1,1]) (.four [9,4,4,4,4,1,1,1]))
theorem cbb9_4218 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) 9 1) bb9_4218=true := by decide +kernel
def bb9_4224 : Cover := (.fork 2 4 (.fork 3 3 (.four [7,3,3,3,3,3,3,3]) (.four [7,4,3,3,3,3,3,2])) (.four [7,4,3,3,3,3,3,2]))
theorem cbb9_4224 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) 4 3) 2 5) 0 9) bb9_4224=true := by decide +kernel
def bb9_4229 : Cover := (.four [8,3,3,3,3,3,3,2])
theorem cbb9_4229 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 9 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) 4 3) 2 5) bb9_4229=true := by decide +kernel
def bb9_4230 : Cover := (.four [7,4,3,3,3,3,3,2])
theorem cbb9_4230 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 9 2) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) 4 3) bb9_4230=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
