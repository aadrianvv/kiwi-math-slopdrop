import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0009 : Cover := (.four [10,7,1,1,1,1])
theorem cbb8_0009 : checkTree 8 (fun _=>true) (fun _=>true) startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 1 10) 3 2) 1 9) 4 1) bb8_0009=true := by decide +kernel
def bb8_0010 : Cover := (.fork 2 7 (.four [11,6,1,1,1,1]) (.fork 0 11 (.four [9,8,1,1,1,1]) (.four [12,6,1,1,1])))
theorem cbb8_0010 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 1 10) 3 2) 1 9) bb8_0010=true := by decide +kernel
def bb8_0016 : Cover := (.fork 2 8 (.four [10,7,1,1,1,1]) (.fork 2 9 (.four [10,7,1,1,1,1]) (.four [10,8,1,1,1])))
theorem cbb8_0016 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 1 10) 3 2) 0 12) bb8_0016=true := by decide +kernel
def bb8_0021 : Cover := (.fork 7 0 (.four [13,7,1]) (.four [13,4,1,1,1,1]))
theorem cbb8_0021 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 1 10) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 1 10) 3 2) bb8_0021=true := by decide +kernel
def bb8_0024 : Cover := (.fork 8 0 (.four [10,7,3,1]) (.four [9,6,3,1,1,1]))
theorem cbb8_0024 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 1 10) bb8_0024=true := by decide +kernel
def bb8_0030 : Cover := (.four [11,6,1,1,1,1])
theorem cbb8_0030 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 5) 0 13) 4 1) bb8_0030=true := by decide +kernel
def bb8_0031 : Cover := (.fork 3 2 (.four [11,6,1,1,1,1]) (.fork 0 12 (.four [11,6,1,1,1,1]) (.four [13,5,1,1,1])))
theorem cbb8_0031 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 1 11) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 5) 0 13) bb8_0031=true := by decide +kernel
def bb8_0037 : Cover := (.fork 1 11 (.four [14,3,1,1,1,1]) (.fork 7 0 (.four [14,6,1]) (.four [14,3,1,1,1,1])))
theorem cbb8_0037 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 1 11) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 5) 1 12) bb8_0037=true := by decide +kernel
def bb8_0043 : Cover := (.fork 2 3 (.four [14,3,1,1,1,1]) (.four [14,5,1,1]))
theorem cbb8_0043 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 1 11) 0 14) 1 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 5) 1 13) bb8_0043=true := by decide +kernel
def bb8_0046 : Cover := (.fork 2 3 (.fork 2 2 (.four [14,3,1,1,1,1]) (.four [14,5,1,1])) (.four [14,6,1]))
theorem cbb8_0046 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 1 11) 0 14) 1 13) 1 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 5) bb8_0046=true := by decide +kernel
def bb8_0053 : Cover := (.fork 0 12 (.four [11,6,1,1,1,1]) (.four [13,5,1,1,1]))
theorem cbb8_0053 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 1 11) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 7) 1 11) bb8_0053=true := by decide +kernel
def bb8_0056 : Cover := (.fork 5 0 (.four [12,8,1]) (.four [12,6,1,1,1]))
theorem cbb8_0056 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 1 11) 2 6) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) 2 7) bb8_0056=true := by decide +kernel
def bb8_0059 : Cover := (.fork 0 12 (.fork 5 0 (.four [11,9,1]) (.four [11,7,1,1,1])) (.four [13,7,1]))
theorem cbb8_0059 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 1 11) 2 6) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 3 3) bb8_0059=true := by decide +kernel
def bb8_0066 : Cover := (.fork 7 0 (.four [9,8,4]) (.four [8,7,3,1,1,1]))
theorem cbb8_0066 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 0 11) 4 1) bb8_0066=true := by decide +kernel
def bb8_0069 : Cover := (.fork 7 0 (.four [8,7,5,1]) (.four [8,6,4,1,1,1]))
theorem cbb8_0069 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 4) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) 0 11) bb8_0069=true := by decide +kernel
def bb8_0072 : Cover := (.fork 6 0 (.four [12,7,2]) (.four [12,5,1,1,1,1]))
theorem cbb8_0072 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 4) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 5 1) bb8_0072=true := by decide +kernel
def bb8_0076 : Cover := (.fork 3 3 (.fork 7 1 (.four [8,7,3,1,1,1]) (.four [7,5,2,2,2,2,1])) (.four [6,5,4,2,2,2]))
theorem cbb8_0076 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) 0 11) bb8_0076=true := by decide +kernel
def bb8_0081 : Cover := (.four [11,2,2,2,2,2])
theorem cbb8_0081 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 5 2) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 0 14) bb8_0081=true := by decide +kernel
def bb8_0084 : Cover := (.four [15,5,1])
theorem cbb8_0084 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 6 0) 0 18) bb8_0084=true := by decide +kernel
def bb8_0087 : Cover := (.four [18,2,1])
theorem cbb8_0087 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 0 15) 0 19) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 6 0) 2 3) 0 23) bb8_0087=true := by decide +kernel
def bb8_0088 : Cover := (.fork 1 4 (.fork 3 1 (.four [19,1,1]) (.four [18,2,1])) (.four [19,1,1]))
theorem cbb8_0088 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 0 19) 0 24) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 6 0) 2 3) bb8_0088=true := by decide +kernel
def bb8_0093 : Cover := (.four [18,2,1])
theorem cbb8_0093 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 0 19) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 6 0) bb8_0093=true := by decide +kernel
def bb8_0099 : Cover := (.four [15,2,2,2])
theorem cbb8_0099 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 0 15) 6 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 0 19) 1 9) 1 7) bb8_0099=true := by decide +kernel
def bb8_0100 : Cover := (.fork 1 8 (.four [15,2,2,2]) (.fork 5 1 (.four [16,3,1,1]) (.four [15,2,2,2])))
theorem cbb8_0100 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 0 19) 1 9) bb8_0100=true := by decide +kernel
def bb8_0105 : Cover := (.fork 1 11 (.fork 0 16 (.four [15,3,2,1]) (.four [17,2,1,1])) (.four [15,4,1,1]))
theorem cbb8_0105 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 0 19) bb8_0105=true := by decide +kernel
def bb8_0111 : Cover := (.fork 0 23 (.four [15,2,2,2]) (.fork 0 25 (.four [16,2,2,1]) (.four [18,1,1,1])))
theorem cbb8_0111 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 0 20) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 1 4) bb8_0111=true := by decide +kernel
def bb8_0119 : Cover := (.fork 4 1 (.four [18,1,1,1]) (.four [16,2,2,1]))
theorem cbb8_0119 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 0 20) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 0 21) 2 2) 0 20) bb8_0119=true := by decide +kernel
def bb8_0122 : Cover := (.fork 1 7 (.four [16,2,2,1]) (.four [18,1,1,1]))
theorem cbb8_0122 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 0 20) 1 5) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 0 21) 2 2) bb8_0122=true := by decide +kernel
def bb8_0125 : Cover := (.four [16,2,2,1])
theorem cbb8_0125 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 0 20) 1 5) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) 0 21) bb8_0125=true := by decide +kernel
def bb8_0126 : Cover := (.four [17,2,1,1])
theorem cbb8_0126 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 0 20) 1 5) 0 22) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 8 0) bb8_0126=true := by decide +kernel
def bb8_0131 : Cover := (.four [13,2,2,2,2])
theorem cbb8_0131 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) 9 0) 0 20) 0 18) bb8_0131=true := by decide +kernel
def bb8_0132 : Cover := (.fork 0 19 (.four [13,2,2,2,2]) (.fork 1 3 (.four [13,2,2,2,2]) (.four [15,2,2,1,1])))
theorem cbb8_0132 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) 0 19) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) 9 0) 0 20) bb8_0132=true := by decide +kernel
def bb8_0138 : Cover := (.fork 0 21 (.four [14,2,2,2,1]) (.four [15,2,2,1,1]))
theorem cbb8_0138 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) 9 0) 0 22) bb8_0138=true := by decide +kernel
def bb8_0141 : Cover := (.fork 0 24 (.four [16,2,1,1,1]) (.four [17,1,1,1,1]))
theorem cbb8_0141 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) 0 21) 0 23) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) 9 0) bb8_0141=true := by decide +kernel
def bb8_0146 : Cover := (.fork 0 18 (.four [11,2,2,2,2,2]) (.four [12,2,2,2,2,1]))
theorem cbb8_0146 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) 2 2) 0 20) bb8_0146=true := by decide +kernel
def bb8_0149 : Cover := (.fork 3 1 (.four [16,1,1,1,1,1]) (.four [14,2,2,1,1,1]))
theorem cbb8_0149 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) 9 1) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) 2 2) bb8_0149=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
