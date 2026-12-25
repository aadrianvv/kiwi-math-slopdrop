import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0266 : Cover := (.fork 1 10 (.four [12,8,5,1,1,1]) (.fork 1 11 (.four [12,11,2,1,1,1]) (.four [12,12,2,1,1])))
theorem cbb9_0266 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 6) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 0 12) bb9_0266=true := by decide +kernel
def bb9_0271 : Cover := (.fork 2 8 (.four [13,8,4,1,1,1]) (.fork 1 10 (.four [13,9,3,1,1,1]) (.four [13,11,3,1])))
theorem cbb9_0271 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 6) 4 3) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) bb9_0271=true := by decide +kernel
def bb9_0279 : Cover := (.four [12,8,5,1,1,1])
theorem cbb9_0279 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 1 10) 0 12) 1 9) bb9_0279=true := by decide +kernel
def bb9_0280 : Cover := (.fork 4 2 (.four [12,10,3,1,1,1]) (.fork 3 7 (.four [12,10,3,1,1,1]) (.four [12,10,4,1,1])))
theorem cbb9_0280 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 1 10) 0 12) bb9_0280=true := by decide +kernel
def bb9_0286 : Cover := (.fork 5 1 (.fork 8 0 (.four [13,9,5,1]) (.four [13,9,3,1,1,1])) (.four [13,8,4,1,1,1]))
theorem cbb9_0286 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 1 10) 4 2) bb9_0286=true := by decide +kernel
def bb9_0291 : Cover := (.fork 3 7 (.four [13,8,4,1,1,1]) (.fork 2 8 (.four [13,8,4,1,1,1]) (.four [13,9,5,1])))
theorem cbb9_0291 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 0 13) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 1 10) bb9_0291=true := by decide +kernel
def bb9_0298 : Cover := (.fork 2 8 (.four [12,11,2,1,1,1]) (.fork 0 12 (.four [12,11,2,1,1,1]) (.four [13,11,2,1,1])))
theorem cbb9_0298 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 1 11) 2 9) bb9_0298=true := by decide +kernel
def bb9_0303 : Cover := (.fork 2 10 (.four [12,11,3,1,1]) (.four [12,11,4,1]))
theorem cbb9_0303 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 1 11) 2 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 1 11) bb9_0303=true := by decide +kernel
def bb9_0307 : Cover := (.fork 6 0 (.four [12,12,4]) (.four [12,11,2,1,1,1]))
theorem cbb9_0307 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 1 11) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 7) bb9_0307=true := by decide +kernel
def bb9_0310 : Cover := (.fork 0 12 (.fork 2 9 (.four [12,12,2,1,1]) (.four [12,12,4])) (.four [13,12,2,1]))
theorem cbb9_0310 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 7) 1 11) 1 12) 3 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) bb9_0310=true := by decide +kernel
def bb9_0318 : Cover := (.fork 3 6 (.four [12,8,5,1,1,1]) (.fork 1 9 (.four [12,8,5,1,1,1]) (.four [12,10,4,1,1])))
theorem cbb9_0318 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 4) 2 8) 5 2) bb9_0318=true := by decide +kernel
def bb9_0323 : Cover := (.four [12,8,5,1,1,1])
theorem cbb9_0323 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 4) 2 8) bb9_0323=true := by decide +kernel
def bb9_0324 : Cover := (.fork 5 1 (.fork 6 0 (.four [12,9,7]) (.four [12,9,4,1,1,1])) (.four [12,9,4,1,1,1]))
theorem cbb9_0324 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 2 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 4) bb9_0324=true := by decide +kernel
def bb9_0331 : Cover := (.four [12,8,5,1,1,1])
theorem cbb9_0331 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 1 9) 3 6) bb9_0331=true := by decide +kernel
def bb9_0332 : Cover := (.fork 1 8 (.fork 4 5 (.four [12,8,5,1,1,1]) (.four [12,8,6,1,1])) (.four [12,9,5,1,1]))
theorem cbb9_0332 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) 3 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 1 9) bb9_0332=true := by decide +kernel
def bb9_0340 : Cover := (.fork 0 12 (.fork 4 5 (.four [12,10,3,1,1,1]) (.four [12,10,5,1])) (.four [13,10,3,1,1]))
theorem cbb9_0340 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 1 10) 2 8) 5 1) bb9_0340=true := by decide +kernel
def bb9_0345 : Cover := (.four [12,10,4,1,1])
theorem cbb9_0345 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) 1 10) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 1 10) 2 8) bb9_0345=true := by decide +kernel
def bb9_0346 : Cover := (.four [12,10,4,1,1])
theorem cbb9_0346 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) 1 10) 2 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 1 10) bb9_0346=true := by decide +kernel
def bb9_0347 : Cover := (.four [12,11,3,1,1])
theorem cbb9_0347 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 4 4) 4 5) 1 10) 1 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) bb9_0347=true := by decide +kernel
def bb9_0351 : Cover := (.fork 4 3 (.four [14,5,5,4]) (.fork 0 17 (.four [14,6,5,3]) (.four [18,5,5])))
theorem cbb9_0351 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 2 6) 7 0) 6 0) bb9_0351=true := by decide +kernel
def bb9_0358 : Cover := (.fork 0 16 (.fork 6 2 (.four [14,6,5,3]) (.four [14,5,5,4])) (.four [17,5,5,1]))
theorem cbb9_0358 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 6 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 2 6) 7 0) 1 8) 0 18) bb9_0358=true := by decide +kernel
def bb9_0363 : Cover := (.four [19,5,4])
theorem cbb9_0363 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 6 1) 0 19) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 2 6) 7 0) 1 8) bb9_0363=true := by decide +kernel
def bb9_0364 : Cover := (.four [14,9,5])
theorem cbb9_0364 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 6 1) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 2 6) 7 0) bb9_0364=true := by decide +kernel
def bb9_0365 : Cover := (.four [14,5,5,2,1,1])
theorem cbb9_0365 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 7 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 2 6) bb9_0365=true := by decide +kernel
def bb9_0373 : Cover := (.fork 1 11 (.four [14,10,1,1,1,1]) (.fork 2 9 (.four [14,10,1,1,1,1]) (.four [14,12,1,1])))
theorem cbb9_0373 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) 3 5) 1 12) bb9_0373=true := by decide +kernel
def bb9_0379 : Cover := (.fork 2 9 (.four [14,10,1,1,1,1]) (.four [14,13,1]))
theorem cbb9_0379 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 1 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) 3 5) 1 13) bb9_0379=true := by decide +kernel
def bb9_0382 : Cover := (.fork 6 0 (.four [14,13,1]) (.four [14,11,1,1,1]))
theorem cbb9_0382 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 1 13) 1 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) 3 5) bb9_0382=true := by decide +kernel
def bb9_0387 : Cover := (.fork 1 11 (.four [14,10,1,1,1,1]) (.fork 2 9 (.four [14,10,1,1,1,1]) (.four [14,12,2])))
theorem cbb9_0387 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) 4 1) 1 12) bb9_0387=true := by decide +kernel
def bb9_0392 : Cover := (.fork 1 13 (.fork 2 9 (.four [14,11,1,1,1]) (.four [14,13,1])) (.four [14,12,1,1]))
theorem cbb9_0392 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 3 6) 1 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) 4 1) bb9_0392=true := by decide +kernel
def bb9_0397 : Cover := (.fork 7 0 (.four [14,11,3]) (.four [14,9,2,1,1,1]))
theorem cbb9_0397 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 3 6) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 6) bb9_0397=true := by decide +kernel
def bb9_0402 : Cover := (.fork 1 10 (.four [14,9,2,1,1,1]) (.fork 4 1 (.four [14,10,1,1,1,1]) (.four [14,11,1,1,1])))
theorem cbb9_0402 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 3 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 7) 1 11) bb9_0402=true := by decide +kernel
def bb9_0407 : Cover := (.fork 2 8 (.four [14,11,1,1,1]) (.four [14,12,2]))
theorem cbb9_0407 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 3 7) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) 3 7) bb9_0407=true := by decide +kernel
def bb9_0410 : Cover := (.fork 5 0 (.four [14,10,4]) (.four [14,8,3,1,1,1]))
theorem cbb9_0410 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 3 7) 3 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) 0 14) bb9_0410=true := by decide +kernel
def bb9_0413 : Cover := (.fork 6 0 (.four [15,9,4]) (.four [15,8,2,1,1,1]))
theorem cbb9_0413 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) 4 2) bb9_0413=true := by decide +kernel
def bb9_0416 : Cover := (.fork 6 0 (.four [14,8,6]) (.four [14,7,4,1,1,1]))
theorem cbb9_0416 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) 5 1) bb9_0416=true := by decide +kernel
def bb9_0419 : Cover := (.four [14,7,4,1,1,1])
theorem cbb9_0419 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 14) 2 7) 5 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 15) bb9_0419=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
