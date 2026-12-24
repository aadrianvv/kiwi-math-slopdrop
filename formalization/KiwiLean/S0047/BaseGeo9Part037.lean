import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_5209 : Cover := (.four [10,4,4,3,3,1,1,1,1])
theorem cbb9_5209 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 3 4) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) bb9_5209=true := by decide +kernel
def bb9_5215 : Cover := (.fork 2 6 (.four [11,4,2,2,2,1,1,1,1,1,1,1]) (.four [11,5,2,2,2,1,1,1,1,1,1]))
theorem cbb9_5215 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 9) 5 2) 3 4) 0 11) 2 7) bb9_5215=true := by decide +kernel
def bb9_5218 : Cover := (.fork 2 8 (.four [11,6,2,2,2,1,1,1,1,1]) (.four [11,7,2,2,2,1,1,1,1]))
theorem cbb9_5218 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 9) 5 2) 3 4) 0 11) bb9_5218=true := by decide +kernel
def bb9_5221 : Cover := (.fork 2 7 (.fork 2 6 (.four [12,4,2,2,2,1,1,1,1,1,1]) (.four [12,5,2,2,2,1,1,1,1,1])) (.four [12,6,2,2,2,1,1,1,1]))
theorem cbb9_5221 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 9) 5 2) 3 4) bb9_5221=true := by decide +kernel
def bb9_5226 : Cover := (.four [11,7,2,2,2,1,1,1,1])
theorem cbb9_5226 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 9) 5 2) bb9_5226=true := by decide +kernel
def bb9_5227 : Cover := (.four [11,4,3,3,3,1,1,1,1])
theorem cbb9_5227 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 5 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 9) bb9_5227=true := by decide +kernel
def bb9_5230 : Cover := (.fork 2 7 (.fork 5 2 (.four [11,5,2,2,2,1,1,1,1,1,1]) (.four [11,5,3,3,3,1,1,1])) (.four [11,6,3,2,2,1,1,1,1]))
theorem cbb9_5230 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 1 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 3 3) 0 11) bb9_5230=true := by decide +kernel
def bb9_5236 : Cover := (.fork 4 2 (.fork 3 2 (.four [12,5,2,2,2,1,1,1,1,1]) (.four [12,6,2,2,2,1,1,1,1])) (.four [12,5,3,3,2,1,1,1]))
theorem cbb9_5236 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 1 10) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 3 3) 1 10) bb9_5236=true := by decide +kernel
def bb9_5241 : Cover := (.four [12,5,3,2,2,1,1,1,1])
theorem cbb9_5241 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 1 10) 0 12) 1 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 3 3) bb9_5241=true := by decide +kernel
def bb9_5242 : Cover := (.four [11,5,3,3,2,1,1,1,1])
theorem cbb9_5242 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 6) 1 10) 3 4) (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) bb9_5242=true := by decide +kernel
def bb9_5248 : Cover := (.fork 0 11 (.four [10,4,4,3,3,3,1]) (.fork 4 3 (.four [12,3,3,3,3,3,1]) (.four [11,4,4,3,3,2,1])))
theorem cbb9_5248 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 11 0) 1 8) 1 7) 3 4) bb9_5248=true := by decide +kernel
def bb9_5254 : Cover := (.fork 0 11 (.fork 2 6 (.four [11,5,3,3,3,2,1]) (.four [11,7,3,2,2,2,1])) (.four [12,5,3,3,2,2,1]))
theorem cbb9_5254 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 11 0) 1 8) 1 7) 4 3) bb9_5254=true := by decide +kernel
def bb9_5259 : Cover := (.four [11,6,3,3,2,2,1])
theorem cbb9_5259 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 3 5) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 11 0) 1 8) 1 7) bb9_5259=true := by decide +kernel
def bb9_5260 : Cover := (.fork 6 2 (.four [11,8,2,2,2,2,1]) (.fork 7 2 (.four [11,6,4,2,2,2,1]) (.four [11,4,3,3,3,3,1])))
theorem cbb9_5260 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 11 0) 1 8) bb9_5260=true := by decide +kernel
def bb9_5265 : Cover := (.fork 5 2 (.four [11,8,2,2,2,2,1]) (.four [11,4,3,3,3,3,1]))
theorem cbb9_5265 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 11 0) bb9_5265=true := by decide +kernel
def bb9_5272 : Cover := (.fork 1 7 (.four [8,4,3,3,3,3,1,1,1,1]) (.fork 3 3 (.four [9,3,3,3,3,3,1,1,1,1]) (.four [10,4,3,3,2,2,1,1,1,1])))
theorem cbb9_5272 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 1 8) 14 0) 0 11) bb9_5272=true := by decide +kernel
def bb9_5277 : Cover := (.fork 3 3 (.four [9,3,3,3,3,3,1,1,1,1]) (.four [10,4,3,3,2,2,1,1,1,1]))
theorem cbb9_5277 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 1 8) 14 0) bb9_5277=true := by decide +kernel
def bb9_5280 : Cover := (.fork 2 3 (.fork 4 2 (.four [7,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [7,3,3,3,2,2,1,1,1,1,1,1,1,1])) (.four [7,3,3,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_5280 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 1 8) bb9_5280=true := by decide +kernel
def bb9_5287 : Cover := (.fork 4 2 (.four [9,2,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [8,3,3,3,3,2,1,1,1,1,1,1]))
theorem cbb9_5287 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 0 11) 2 3) bb9_5287=true := by decide +kernel
def bb9_5291 : Cover := (.fork 3 3 (.fork 5 2 (.four [11,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [11,3,3,3,2,2,1,1,1,1])) (.four [11,3,3,2,2,2,1,1,1,1,1]))
theorem cbb9_5291 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 1 9) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 0 11) 1 9) bb9_5291=true := by decide +kernel
def bb9_5296 : Cover := (.four [10,3,3,2,2,2,1,1,1,1,1,1])
theorem cbb9_5296 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 1 9) 2 4) 1 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 0 11) bb9_5296=true := by decide +kernel
def bb9_5298 : Cover := (.fork 4 2 (.fork 1 10 (.four [10,2,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [12,2,2,2,2,2,1,1,1,1,1,1])) (.four [10,3,3,3,2,2,1,1,1,1,1]))
theorem cbb9_5298 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 1 9) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) 2 3) bb9_5298=true := by decide +kernel
def bb9_5303 : Cover := (.four [10,3,3,2,2,2,1,1,1,1,1,1])
theorem cbb9_5303 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 1 9) 0 12) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 2 4) bb9_5303=true := by decide +kernel
def bb9_5308 : Cover := (.fork 5 2 (.four [10,2,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [9,3,3,3,3,2,1,1,1,1,1]))
theorem cbb9_5308 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 3 3) 1 8) 1 7) 0 11) bb9_5308=true := by decide +kernel
def bb9_5311 : Cover := (.fork 2 5 (.fork 5 2 (.four [11,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [11,3,3,3,2,2,1,1,1,1])) (.four [10,3,3,2,2,2,1,1,1,1,1,1]))
theorem cbb9_5311 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 2 5) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 3 3) 1 8) 1 7) bb9_5311=true := by decide +kernel
def bb9_5316 : Cover := (.fork 4 2 (.fork 0 11 (.four [11,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [12,2,2,2,2,2,1,1,1,1,1,1])) (.four [10,3,3,3,2,2,1,1,1,1,1]))
theorem cbb9_5316 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 2 5) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 3 3) 1 8) bb9_5316=true := by decide +kernel
def bb9_5321 : Cover := (.four [10,3,3,2,2,2,1,1,1,1,1,1])
theorem cbb9_5321 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 2 5) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) 3 3) bb9_5321=true := by decide +kernel
def bb9_5322 : Cover := (.four [8,4,3,3,2,2,1,1,1,1,1,1])
theorem cbb9_5322 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 11 1) 2 5) 3 4) (upperCut (upperCut (fun _=>tri 9) 0 12) 10 1) bb9_5322=true := by decide +kernel
def bb9_5326 : Cover := (.four [10,2,2,2,2,2,2,2,2,2])
theorem cbb9_5326 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 3 2) 14 0) bb9_5326=true := by decide +kernel
def bb9_5329 : Cover := (.fork 2 3 (.fork 2 2 (.four [3,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1]) (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1])) (.four [6,2,2,2,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_5329 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 3 2) 0 11) 1 7) bb9_5329=true := by decide +kernel
def bb9_5334 : Cover := (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1])
theorem cbb9_5334 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 14 1) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 3 2) 0 11) bb9_5334=true := by decide +kernel
def bb9_5335 : Cover := (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1])
theorem cbb9_5335 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 14 1) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 3 2) bb9_5335=true := by decide +kernel
def bb9_5340 : Cover := (.fork 1 7 (.four [9,2,2,2,2,2,2,1,1,1,1,1,1,1]) (.fork 2 5 (.four [10,2,2,2,2,2,2,1,1,1,1,1,1]) (.four [11,4,2,2,2,2,2,1,1,1])))
theorem cbb9_5340 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 11 1) 3 3) 0 11) 1 8) bb9_5340=true := by decide +kernel
def bb9_5345 : Cover := (.fork 1 9 (.fork 2 5 (.four [11,2,2,2,2,2,2,1,1,1,1,1]) (.four [11,5,2,2,2,2,2,1,1])) (.four [11,3,2,2,2,2,2,1,1,1,1]))
theorem cbb9_5345 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 11 1) 3 3) 0 11) bb9_5345=true := by decide +kernel
def bb9_5350 : Cover := (.fork 2 4 (.fork 1 9 (.four [10,2,2,2,2,2,2,1,1,1,1,1,1]) (.four [12,3,2,2,2,2,2,1,1,1])) (.four [12,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_5350 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 11 1) 3 3) bb9_5350=true := by decide +kernel
def bb9_5356 : Cover := (.fork 0 11 (.fork 1 8 (.four [11,2,2,2,2,2,2,1,1,1,1,1]) (.four [11,4,2,2,2,2,2,1,1,1])) (.four [12,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_5356 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 11 1) 2 5) bb9_5356=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
