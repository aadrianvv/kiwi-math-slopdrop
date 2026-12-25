import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0011 : Cover := (.four [23,1,1,1,1,1])
theorem cbb9_0011 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) 4 1) 2 4) bb9_0011=true := by decide +kernel
def bb9_0013 : Cover := (.four [22,2,1,1,1,1])
theorem cbb9_0013 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) 4 1) 0 25) bb9_0013=true := by decide +kernel
def bb9_0014 : Cover := (.fork 0 26 (.four [23,1,1,1,1,1]) (.fork 1 7 (.four [23,1,1,1,1,1]) (.four [25,1,1,1])))
theorem cbb9_0014 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 2 5) 0 26) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) 4 1) bb9_0014=true := by decide +kernel
def bb9_0020 : Cover := (.four [21,3,1,1,1,1])
theorem cbb9_0020 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) 0 25) bb9_0020=true := by decide +kernel
def bb9_0022 : Cover := (.fork 1 8 (.four [23,1,1,1,1,1]) (.four [24,1,1,1,1]))
theorem cbb9_0022 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 2) 0 26) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) 0 26) bb9_0022=true := by decide +kernel
def bb9_0025 : Cover := (.fork 1 7 (.four [23,1,1,1,1,1]) (.four [24,1,1,1,1]))
theorem cbb9_0025 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 2) 0 26) 0 27) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) 0 27) bb9_0025=true := by decide +kernel
def bb9_0028 : Cover := (.fork 7 0 (.four [26,1,1]) (.four [23,1,1,1,1,1]))
theorem cbb9_0028 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 0 28) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) 0 30) bb9_0028=true := by decide +kernel
def bb9_0031 : Cover := (.fork 5 0 (.four [26,1,1]) (.four [23,1,1,1,1,1]))
theorem cbb9_0031 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 0 31) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) 3 2) bb9_0031=true := by decide +kernel
def bb9_0034 : Cover := (.fork 7 0 (.four [20,3,3,2]) (.four [17,3,3,3,1,1]))
theorem cbb9_0034 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 10) bb9_0034=true := by decide +kernel
def bb9_0038 : Cover := (.fork 6 0 (.four [18,9,1]) (.four [16,8,1,1,1,1]))
theorem cbb9_0038 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 3 2) bb9_0038=true := by decide +kernel
def bb9_0042 : Cover := (.fork 7 0 (.four [17,10,1]) (.four [14,10,1,1,1,1]))
theorem cbb9_0042 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 1 11) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) 1 13) bb9_0042=true := by decide +kernel
def bb9_0045 : Cover := (.fork 6 0 (.four [16,11,1]) (.four [14,10,1,1,1,1]))
theorem cbb9_0045 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 1 11) 3 3) 1 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 5 1) bb9_0045=true := by decide +kernel
def bb9_0052 : Cover := (.four [18,4,3,1,1,1])
theorem cbb9_0052 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) 1 9) 1 6) 0 25) bb9_0052=true := by decide +kernel
def bb9_0055 : Cover := (.fork 4 2 (.four [25,2,1]) (.four [24,3,1]))
theorem cbb9_0055 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 5 2) 0 26) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) 1 9) 1 6) 1 4) 7 0) bb9_0055=true := by decide +kernel
def bb9_0058 : Cover := (.fork 0 28 (.four [21,3,1,1,1,1]) (.four [22,2,1,1,1,1]))
theorem cbb9_0058 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 5 2) 0 26) 7 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) 1 9) 1 6) 1 4) bb9_0058=true := by decide +kernel
def bb9_0061 : Cover := (.four [21,3,1,1,1,1])
theorem cbb9_0061 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 5 2) 0 26) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) 1 9) 1 6) bb9_0061=true := by decide +kernel
def bb9_0062 : Cover := (.four [15,7,2,2,1,1])
theorem cbb9_0062 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 5 2) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) 1 9) bb9_0062=true := by decide +kernel
def bb9_0063 : Cover := (.four [12,10,2,2,1,1])
theorem cbb9_0063 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 5 2) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 6 1) bb9_0063=true := by decide +kernel
def bb9_0067 : Cover := (.fork 5 2 (.four [14,9,2,1,1,1]) (.four [13,8,3,2,1,1]))
theorem cbb9_0067 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 20) 0 17) bb9_0067=true := by decide +kernel
def bb9_0072 : Cover := (.fork 1 12 (.four [18,7,3]) (.four [18,8,2]))
theorem cbb9_0072 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 20) 8 0) 7 0) bb9_0072=true := by decide +kernel
def bb9_0075 : Cover := (.fork 1 11 (.four [18,6,3,1]) (.four [18,7,2,1]))
theorem cbb9_0075 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 18) 7 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 20) 8 0) bb9_0075=true := by decide +kernel
def bb9_0079 : Cover := (.fork 1 10 (.four [18,5,3,1,1]) (.four [18,6,2,1,1]))
theorem cbb9_0079 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 18) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 20) 9 0) bb9_0079=true := by decide +kernel
def bb9_0082 : Cover := (.fork 1 9 (.four [18,4,3,1,1,1]) (.four [18,5,2,1,1,1]))
theorem cbb9_0082 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 18) 8 1) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 20) bb9_0082=true := by decide +kernel
def bb9_0088 : Cover := (.fork 1 9 (.four [21,4,3]) (.four [21,5,2]))
theorem cbb9_0088 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 23) 8 0) 7 0) bb9_0088=true := by decide +kernel
def bb9_0091 : Cover := (.fork 1 8 (.four [21,3,3,1]) (.four [21,4,2,1]))
theorem cbb9_0091 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 7 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 23) 8 0) bb9_0091=true := by decide +kernel
def bb9_0094 : Cover := (.fork 4 2 (.four [21,2,2,1,1,1]) (.four [19,3,3,1,1,1]))
theorem cbb9_0094 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 23) bb9_0094=true := by decide +kernel
def bb9_0100 : Cover := (.fork 4 2 (.four [21,2,2,1,1,1]) (.four [19,3,3,1,1,1]))
theorem cbb9_0100 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 25) 2 3) 0 24) bb9_0100=true := by decide +kernel
def bb9_0103 : Cover := (.fork 4 2 (.four [21,2,2,1,1,1]) (.four [19,3,3,1,1,1]))
theorem cbb9_0103 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) 0 25) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 25) 2 3) bb9_0103=true := by decide +kernel
def bb9_0106 : Cover := (.four [19,3,3,1,1,1])
theorem cbb9_0106 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 0 25) bb9_0106=true := by decide +kernel
def bb9_0109 : Cover := (.fork 3 2 (.four [21,2,2,1,1,1]) (.four [19,3,3,1,1,1]))
theorem cbb9_0109 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) 0 26) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 1 4) 1 3) bb9_0109=true := by decide +kernel
def bb9_0112 : Cover := (.fork 0 27 (.four [19,3,3,1,1,1]) (.four [21,2,2,1,1,1]))
theorem cbb9_0112 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) 0 26) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) 1 4) bb9_0112=true := by decide +kernel
def bb9_0115 : Cover := (.four [20,3,2,1,1,1])
theorem cbb9_0115 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 0 21) 0 24) 0 26) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) 3 3) bb9_0115=true := by decide +kernel
def bb9_0116 : Cover := (.four [11,4,4,4,2,2,1])
theorem cbb9_0116 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 5 2) 6 2) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 2 5) bb9_0116=true := by decide +kernel
def bb9_0121 : Cover := (.fork 0 23 (.four [15,6,6,1]) (.four [23,3,2]))
theorem cbb9_0121 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 7 0) 1 11) 3 3) 1 9) bb9_0121=true := by decide +kernel
def bb9_0124 : Cover := (.fork 0 20 (.four [11,10,6,1]) (.four [21,5,2]))
theorem cbb9_0124 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 2 6) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 7 0) 1 11) 3 3) bb9_0124=true := by decide +kernel
def bb9_0127 : Cover := (.fork 1 9 (.fork 0 19 (.four [11,6,6,4,1]) (.four [20,5,3])) (.four [10,10,6,2]))
theorem cbb9_0127 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 2 6) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 7 0) 1 11) bb9_0127=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
