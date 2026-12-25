import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0285 : Cover := (.fork 6 0 (.four [12,6,3]) (.four [12,3,2,2,1,1]))
theorem cbb8_0285 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 0 10) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) bb8_0285=true := by decide +kernel
def bb8_0291 : Cover := (.four [8,6,2,2,2,1])
theorem cbb8_0291 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 3 4) 0 10) 1 8) bb8_0291=true := by decide +kernel
def bb8_0292 : Cover := (.fork 5 1 (.fork 2 7 (.four [9,8,1,1,1,1]) (.four [9,9,1,1,1])) (.four [9,6,2,2,1,1]))
theorem cbb8_0292 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 3 4) 0 10) bb8_0292=true := by decide +kernel
def bb8_0297 : Cover := (.fork 2 6 (.fork 6 0 (.four [11,8,2]) (.four [11,5,2,1,1,1])) (.four [11,6,2,1,1]))
theorem cbb8_0297 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 3 4) bb8_0297=true := by decide +kernel
def bb8_0303 : Cover := (.fork 6 0 (.four [8,8,5]) (.four [8,7,2,2,1,1]))
theorem cbb8_0303 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) 3 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 4 3) bb8_0303=true := by decide +kernel
def bb8_0307 : Cover := (.fork 2 6 (.fork 0 9 (.four [8,8,2,1,1,1]) (.four [10,8,2,1])) (.four [8,8,3,1,1]))
theorem cbb8_0307 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) 3 5) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 3 5) bb8_0307=true := by decide +kernel
def bb8_0312 : Cover := (.four [8,8,3,1,1])
theorem cbb8_0312 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 1 8) 3 5) 4 4) 3 6) (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) bb8_0312=true := by decide +kernel
def bb8_0315 : Cover := (.fork 3 3 (.fork 0 12 (.four [5,3,3,3,3,3,1]) (.four [8,3,3,3,2,2])) (.four [5,4,3,3,3,3]))
theorem cbb8_0315 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 5 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 3) 1 6) bb8_0315=true := by decide +kernel
def bb8_0320 : Cover := (.four [7,3,3,3,3,2])
theorem cbb8_0320 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 1 7) (upperCut (upperCut (fun _=>tri 8) 10 0) 4 3) bb8_0320=true := by decide +kernel
def bb8_0322 : Cover := (.fork 0 8 (.fork 7 1 (.four [6,5,4,4,1,1]) (.four [5,4,3,3,3,3])) (.four [8,3,3,3,2,2]))
theorem cbb8_0322 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) (upperCut (upperCut (fun _=>tri 8) 10 0) 5 3) bb8_0322=true := by decide +kernel
def bb8_0333 : Cover := (.four [4,4,4,4,3,2])
theorem cbb8_0333 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) 3 4) 2 4) 0 5) 8 2) bb8_0333=true := by decide +kernel
def bb8_0334 : Cover := (.fork 0 4 (.fork 7 3 (.kernel 4 [4,4,4,4,4,4,3,3,3,2] [4,4,4,4,4,4,4,3,3,3]) (.four [4,4,4,4,4,1])) (.four [4,4,4,4,3,2]))
theorem cbb8_0334 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) 3 4) 2 4) 0 5) bb8_0334=true := by decide +kernel
def bb8_0339 : Cover := (.four [4,4,4,4,3,2])
theorem cbb8_0339 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) 3 4) 2 4) bb8_0339=true := by decide +kernel
def bb8_0340 : Cover := (.four [4,4,4,4,3,2])
theorem cbb8_0340 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) 3 4) bb8_0340=true := by decide +kernel
def bb8_0343 : Cover := (.fork 6 3 (.four [5,5,4,3,2,2]) (.fork 4 4 (.four [5,5,4,4,2,1]) (.four [5,5,5,4,1,1])))
theorem cbb8_0343 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) 1 5) 0 5) bb8_0343=true := by decide +kernel
def bb8_0348 : Cover := (.four [5,5,5,3,2,1])
theorem cbb8_0348 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 3 5) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) 1 5) bb8_0348=true := by decide +kernel
def bb8_0349 : Cover := (.fork 6 2 (.four [6,6,4,2,2,1]) (.four [6,6,4,3,1,1]))
theorem cbb8_0349 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 3 5) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 0 6) bb8_0349=true := by decide +kernel
def bb8_0353 : Cover := (.four [7,5,3,2,2,2])
theorem cbb8_0353 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) 6 2) bb8_0353=true := by decide +kernel
def bb8_0354 : Cover := (.fork 8 0 (.four [7,5,4,4,1]) (.fork 2 4 (.four [4,4,4,4,3,2]) (.four [7,4,4,3,2,1])))
theorem cbb8_0354 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 7) 6 3) (upperCut (upperCut (fun _=>tri 8) 10 0) 0 7) bb8_0354=true := by decide +kernel
def bb8_0363 : Cover := (.fork 0 11 (.four [8,5,5,3]) (.four [12,4,4,1]))
theorem cbb8_0363 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 6 1) 1 6) 7 0) 6 0) bb8_0363=true := by decide +kernel
def bb8_0366 : Cover := (.fork 0 10 (.four [8,5,5,3]) (.four [11,4,4,2]))
theorem cbb8_0366 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 8) 6 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 6 1) 1 6) 7 0) bb8_0366=true := by decide +kernel
def bb8_0369 : Cover := (.fork 3 4 (.four [8,4,4,3,1,1]) (.four [8,5,5,1,1,1]))
theorem cbb8_0369 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 8) 7 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 6 1) 1 6) bb8_0369=true := by decide +kernel
def bb8_0372 : Cover := (.four [8,7,3,1,1,1])
theorem cbb8_0372 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 8) 1 7) (upperCut (upperCut (fun _=>tri 8) 10 0) 6 1) bb8_0372=true := by decide +kernel
def bb8_0373 : Cover := (.fork 2 4 (.four [5,4,4,4,2,2]) (.four [6,5,4,3,2,1]))
theorem cbb8_0373 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 5 3) 4 4) 5 4) 0 8) 6 2) (upperCut (fun _=>tri 8) 10 0) bb8_0373=true := by decide +kernel
def bb8_0382 : Cover := (.kernel 3 [4,3,3,2,2,1,1,1,1,1,1,1,1] [6,4,4,4,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0382 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) 6 2) bb8_0382=true := by decide +kernel
def bb8_0384 : Cover := (.fork 3 3 (.kernel 2 [3,3,3,3,3,3,3,1,1,1,1,1,1,1,1] [6,4,4,3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.kernel 4 [4,4,4,4,3,3,3,1,1,1,1] [6,4,4,4,4,4,4,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0384 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) 7 2) bb8_0384=true := by decide +kernel
def bb8_0388 : Cover := (.kernel 3 [3,3,3,3,3,3,3,3,1,1,1,1,1] [6,4,4,3,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0388 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 6 3) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) 3 3) bb8_0388=true := by decide +kernel
def bb8_0390 : Cover := (.kernel 4 [4,4,4,4,3,3,3,3,1,1,1] [6,4,4,4,4,3,3,3,3,1,1,1,1,1,1,1])
theorem cbb8_0390 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 6 3) 7 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) 5 3) bb8_0390=true := by decide +kernel
def bb8_0392 : Cover := (.fork 6 3 (.kernel 4 [4,4,4,4,4,4,3,3,1,1,1,1] [4,4,4,4,4,4,3,3,3,1,1,1,1,1]) (.fork 7 3 (.kernel 4 [4,4,4,4,4,4,4,3,1,1,1] [4,4,4,4,4,4,4,3,3,1,1,1,1]) (.four [4,4,4,4,2,1,1,1])))
theorem cbb8_0392 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 6 3) 7 3) 3 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) 0 4) bb8_0392=true := by decide +kernel
def bb8_0397 : Cover := (.fork 6 3 (.kernel 4 [5,4,4,4,4,4,3,3,1,1,1] [6,4,4,4,4,4,3,3,3,1,1,1,1]) (.four [4,4,4,4,2,1,1,1]))
theorem cbb8_0397 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 6 3) 7 3) 3 4) 5 4) 0 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) 20 0) bb8_0397=true := by decide +kernel
def bb8_0400 : Cover := (.kernel 2 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,4,4,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0400 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 20 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 9 1) bb8_0400=true := by decide +kernel
def bb8_0403 : Cover := (.fork 3 3 (.fork 11 1 (.kernel 4 [4,3,3,3,3,3,3,2,2,2,1] [6,4,4,3,3,3,3,3,3,3,3,1,1]) (.kernel 3 [3,3,3,3,3,2,2,2,2,2,2,2] [6,4,4,3,3,3,3,3,3,3,3,3,2])) (.kernel 4 [4,4,4,4,2,2,2,2,2,2,1] [6,4,4,4,4,4,4,3,3,3,2,2,2]))
theorem cbb8_0403 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 15 0) 13 0) bb8_0403=true := by decide +kernel
def bb8_0408 : Cover := (.fork 14 0 (.kernel 3 [3,3,3,2,2,2,2,2,2,2,1,1,1,1] [6,4,4,4,4,4,3,3,3,3,3,2,2,2]) (.kernel 2 [3,3,2,2,2,2,2,2,2,2,1,1,1,1,1] [6,4,4,4,4,3,3,3,3,3,2,2,2,2,2]))
theorem cbb8_0408 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 9 2) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) 15 0) bb8_0408=true := by decide +kernel
def bb8_0411 : Cover := (.kernel 2 [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] [6,4,4,4,4,3,3,3,3,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb8_0411 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 9 2) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 1 4) bb8_0411=true := by decide +kernel
def bb8_0419 : Cover := (.kernel 3 [5,5,2,2,2,2,2,2,2,2,2,2,1,1] [6,5,3,3,2,2,2,2,2,2,2,2,2,2,2])
theorem cbb8_0419 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 6 2) 4 2) 1 5) bb8_0419=true := by decide +kernel
def bb8_0421 : Cover := (.fork 2 2 (.fork 13 1 (.kernel 2 [6,6,2,2,2,2,2,2,2,2,2,2,2,1,1] [6,6,2,2,2,2,2,2,2,2,2,2,2,1,1]) (.four [3,2,2,2,2,2,2,2,2,2])) (.four [3,2,2,2,2,2,2,2,2,1,1]))
theorem cbb8_0421 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 5) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 6) 2 4) 15 0) 3 3) 2 3) 6 2) 4 2) 3 2) bb8_0421=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
