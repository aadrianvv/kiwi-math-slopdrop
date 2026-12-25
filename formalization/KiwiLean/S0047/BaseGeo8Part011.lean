import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_1601 : Cover := (.fork 3 2 (.four [10,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,3,1,1,1,1,1,1,1,1]))
theorem cbb8_1601 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 8) 4 1) 2 6) 0 10) bb8_1601=true := by decide +kernel
def bb8_1604 : Cover := (.four [11,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_1604 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) 0 11) (upperCut (upperCut (fun _=>tri 8) 4 1) 2 6) bb8_1604=true := by decide +kernel
def bb8_1606 : Cover := (.fork 0 10 (.fork 2 7 (.four [9,2,1,1,1,1,1,1,1,1,1,1]) (.four [9,4,1,1,1,1,1,1,1,1])) (.four [11,2,1,1,1,1,1,1,1,1]))
theorem cbb8_1606 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) 2 7) (upperCut (upperCut (fun _=>tri 8) 4 1) 3 1) bb8_1606=true := by decide +kernel
def bb8_1611 : Cover := (.four [9,3,1,1,1,1,1,1,1,1,1])
theorem cbb8_1611 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) 2 7) 3 2) (upperCut (fun _=>tri 8) 4 1) bb8_1611=true := by decide +kernel
def bb8_1612 : Cover := (.four [6,3,2,2,2,1,1,1,1,1,1])
theorem cbb8_1612 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 4) 2 5) 1 7) 2 6) 4 2) (fun _=>tri 8) bb8_1612=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
