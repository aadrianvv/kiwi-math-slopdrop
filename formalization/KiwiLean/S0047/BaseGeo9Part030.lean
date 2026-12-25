import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4231 : Cover := (.four [4,4,4,4,4,3,3,2])
theorem cbb9_4231 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 9 2) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 12 0) bb9_4231=true := by decide +kernel
def bb9_4239 : Cover := (.fork 2 4 (.kernel 2 [7,7,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1] [7,7,4,4,4,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4239 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) 0 8) 0 7) 2 5) bb9_4239=true := by decide +kernel
def bb9_4242 : Cover := (.fork 2 6 (.four [7,4,4,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,5,4,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4242 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) 0 8) 0 7) bb9_4242=true := by decide +kernel
def bb9_4246 : Cover := (.fork 2 4 (.fork 4 3 (.kernel 2 [8,7,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1] [8,7,4,4,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,4,4,2,1,1,1,1,1,1,1,1,1,1])) (.four [7,4,4,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4246 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) 0 8) 2 5) bb9_4246=true := by decide +kernel
def bb9_4251 : Cover := (.fork 2 6 (.four [8,4,4,2,1,1,1,1,1,1,1,1,1,1]) (.four [8,5,4,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4251 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 0 8) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) 0 8) bb9_4251=true := by decide +kernel
def bb9_4256 : Cover := (.fork 2 4 (.fork 4 3 (.four [8,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,4,4,2,1,1,1,1,1,1,1,1,1])) (.four [8,4,4,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4256 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) 0 9) 2 5) bb9_4256=true := by decide +kernel
def bb9_4261 : Cover := (.four [9,4,4,2,1,1,1,1,1,1,1,1,1])
theorem cbb9_4261 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 0 9) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) 0 9) bb9_4261=true := by decide +kernel
def bb9_4262 : Cover := (.fork 4 3 (.fork 2 5 (.four [9,3,3,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,5,3,2,1,1,1,1,1,1,1,1])) (.four [10,4,4,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4262 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 7 2) bb9_4262=true := by decide +kernel
def bb9_4269 : Cover := (.four [7,6,4,4,1,1,1,1,1,1,1])
theorem cbb9_4269 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 15 0) 0 8) bb9_4269=true := by decide +kernel
def bb9_4270 : Cover := (.fork 0 9 (.fork 2 5 (.four [9,4,4,4,1,1,1,1,1,1,1]) (.four [9,6,3,3,1,1,1,1,1,1,1])) (.four [10,4,4,3,1,1,1,1,1,1,1]))
theorem cbb9_4270 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 7 3) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) 15 0) bb9_4270=true := by decide +kernel
def bb9_4275 : Cover := (.fork 2 4 (.fork 3 3 (.four [6,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,4,4,3,1,1,1,1,1,1,1,1,1,1,1])) (.four [7,4,3,3,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4275 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 7 3) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 1 7) bb9_4275=true := by decide +kernel
def bb9_4282 : Cover := (.fork 2 4 (.fork 13 0 (.four [8,7,4,4,1,1,1,1,1]) (.four [8,7,4,3,1,1,1,1,1,1])) (.four [8,7,4,3,1,1,1,1,1,1]))
theorem cbb9_4282 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 14 0) 2 5) bb9_4282=true := by decide +kernel
def bb9_4287 : Cover := (.four [8,7,4,3,1,1,1,1,1,1])
theorem cbb9_4287 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 1 8) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 14 0) bb9_4287=true := by decide +kernel
def bb9_4289 : Cover := (.fork 3 3 (.fork 0 9 (.four [7,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,3,3,3,1,1,1,1,1,1,1,1,1,1])) (.four [7,4,4,3,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4289 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 1 8) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) 2 4) bb9_4289=true := by decide +kernel
def bb9_4294 : Cover := (.four [8,4,3,3,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4294 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 1 8) 14 1) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 8 1) bb9_4294=true := by decide +kernel
def bb9_4296 : Cover := (.fork 4 3 (.four [7,7,3,3,3,1,1,1,1,1]) (.four [7,5,4,4,3,1,1,1,1,1]))
theorem cbb9_4296 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 14 0) bb9_4296=true := by decide +kernel
def bb9_4303 : Cover := (.fork 0 9 (.four [6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,3,3,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4303 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 7 2) 2 4) 3 3) 2 3) bb9_4303=true := by decide +kernel
def bb9_4306 : Cover := (.fork 1 7 (.four [7,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,4,3,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4306 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 7 2) 2 4) 3 3) bb9_4306=true := by decide +kernel
def bb9_4309 : Cover := (.four [6,4,4,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4309 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 7 2) 2 4) bb9_4309=true := by decide +kernel
def bb9_4310 : Cover := (.four [6,4,4,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4310 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 7 2) bb9_4310=true := by decide +kernel
def bb9_4312 : Cover := (.fork 2 4 (.fork 1 7 (.four [7,5,4,3,3,1,1,1,1,1,1]) (.four [8,5,3,3,3,1,1,1,1,1,1])) (.four [7,6,3,3,3,1,1,1,1,1,1]))
theorem cbb9_4312 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) 7 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) 15 0) bb9_4312=true := by decide +kernel
def bb9_4317 : Cover := (.four [4,4,3,3,3,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4317 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 8 2) 14 1) 7 3) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 9 1) bb9_4317=true := by decide +kernel
def bb9_4322 : Cover := (.fork 2 5 (.fork 1 7 (.four [5,3,3,3,3,3,3,3,2]) (.four [6,3,3,3,3,3,3,2,2])) (.four [7,3,3,3,3,3,2,2,2]))
theorem cbb9_4322 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 14 0) 13 0) bb9_4322=true := by decide +kernel
def bb9_4327 : Cover := (.four [4,3,3,3,3,3,3,2,2,2])
theorem cbb9_4327 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 14 0) bb9_4327=true := by decide +kernel
def bb9_4330 : Cover := (.fork 11 1 (.fork 10 1 (.four [6,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [6,3,3,2,2,2,2,1,1,1,1,1,1,1,1])) (.four [3,3,3,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_4330 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 0 7) 7 2) bb9_4330=true := by decide +kernel
def bb9_4337 : Cover := (.fork 2 3 (.fork 11 1 (.kernel 2 [7,7,3,3,3,3,3,3,2,2,1,1,1,1,1,1,1,1] [7,7,3,3,3,3,3,3,2,2,2,1,1,1,1,1,1,1,1]) (.four [4,3,3,3,2,2,2,2,2,2,1,1,1])) (.four [4,3,3,3,2,2,2,2,2,1,1,1,1,1]))
theorem cbb9_4337 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 0 7) 8 2) 2 4) bb9_4337=true := by decide +kernel
def bb9_4342 : Cover := (.four [6,3,3,3,2,2,2,2,1,1,1,1,1])
theorem cbb9_4342 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) 7 3) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 0 7) 8 2) bb9_4342=true := by decide +kernel
def bb9_4343 : Cover := (.fork 2 3 (.fork 9 2 (.four [3,3,3,3,3,2,2,2,2,1,1,1,1,1]) (.four [3,3,3,3,3,3,3,2,1,1,1,1,1])) (.four [4,3,3,3,3,3,2,2,1,1,1,1,1]))
theorem cbb9_4343 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) 7 3) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 0 7) bb9_4343=true := by decide +kernel
def bb9_4349 : Cover := (.four [3,3,3,2,2,2,2,2,2,2,1,1,1,1,1])
theorem cbb9_4349 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) 7 2) bb9_4349=true := by decide +kernel
def bb9_4350 : Cover := (.fork 2 3 (.fork 8 2 (.four [4,3,3,3,2,2,2,2,2,1,1,1,1,1]) (.four [4,3,3,3,3,3,2,2,1,1,1,1,1])) (.four [4,3,3,3,3,3,2,2,1,1,1,1,1]))
theorem cbb9_4350 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 14 1) 0 8) 7 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 0 8) bb9_4350=true := by decide +kernel
def bb9_4358 : Cover := (.four [4,3,3,3,3,3,3,2,2,2])
theorem cbb9_4358 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 1 7) 0 9) 14 0) bb9_4358=true := by decide +kernel
def bb9_4359 : Cover := (.fork 2 3 (.fork 7 2 (.four [5,3,3,2,2,2,2,2,2,1,1,1,1,1]) (.four [4,3,3,3,3,3,2,2,1,1,1,1,1])) (.four [5,3,3,3,3,2,2,2,1,1,1,1,1]))
theorem cbb9_4359 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 0 9) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 1 7) 0 9) bb9_4359=true := by decide +kernel
def bb9_4364 : Cover := (.four [3,3,3,3,3,3,2,2,2,1,1,1,1])
theorem cbb9_4364 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) 1 7) bb9_4364=true := by decide +kernel
def bb9_4365 : Cover := (.four [3,3,3,3,3,3,2,2,2,1,1,1,1])
theorem cbb9_4365 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 0 9) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 3 3) bb9_4365=true := by decide +kernel
def bb9_4368 : Cover := (.fork 0 8 (.fork 5 3 (.four [6,3,3,3,3,3,3,2,2]) (.four [4,4,4,4,3,3,2,2,2])) (.four [5,4,4,3,3,3,2,2,2]))
theorem cbb9_4368 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 13 0) 2 4) bb9_4368=true := by decide +kernel
def bb9_4373 : Cover := (.four [5,4,4,3,3,3,2,2,2])
theorem cbb9_4373 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 6 3) 12 1) 9 2) 3 4) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 3 4) 13 0) bb9_4373=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
