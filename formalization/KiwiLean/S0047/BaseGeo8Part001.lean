import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0152 : Cover := (.fork 6 1 (.four [15,2,1,1,1,1]) (.four [11,2,2,2,2,2]))
theorem cbb8_0152 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) 9 1) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) 1 5) bb8_0152=true := by decide +kernel
def bb8_0155 : Cover := (.fork 4 1 (.four [15,2,1,1,1,1]) (.four [12,2,2,2,2,1]))
theorem cbb8_0155 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 8 1) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 3) bb8_0155=true := by decide +kernel
def bb8_0161 : Cover := (.fork 5 1 (.four [15,2,1,1,1,1]) (.four [12,2,2,2,2,1]))
theorem cbb8_0161 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) 3 2) 0 17) bb8_0161=true := by decide +kernel
def bb8_0165 : Cover := (.fork 0 18 (.fork 1 6 (.four [13,2,2,2,1,1]) (.four [15,2,1,1,1,1])) (.four [14,2,2,1,1,1]))
theorem cbb8_0165 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) 3 2) 0 19) bb8_0165=true := by decide +kernel
def bb8_0170 : Cover := (.four [14,2,2,1,1,1])
theorem cbb8_0170 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 0 18) 0 20) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) 3 2) bb8_0170=true := by decide +kernel
def bb8_0173 : Cover := (.four [15,2,2,2])
theorem cbb8_0173 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) 0 16) 8 0) bb8_0173=true := by decide +kernel
def bb8_0175 : Cover := (.fork 3 3 (.fork 1 6 (.four [12,2,2,2,2,1]) (.four [15,2,1,1,1,1])) (.four [13,2,2,2,1,1]))
theorem cbb8_0175 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 3 3) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) 0 16) 0 15) bb8_0175=true := by decide +kernel
def bb8_0180 : Cover := (.four [13,2,2,2,1,1])
theorem cbb8_0180 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 3 3) 8 1) 0 16) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) 0 16) bb8_0180=true := by decide +kernel
def bb8_0181 : Cover := (.four [13,2,2,2,1,1])
theorem cbb8_0181 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 3 3) 0 17) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) 2 4) bb8_0181=true := by decide +kernel
def bb8_0182 : Cover := (.fork 1 6 (.fork 0 16 (.four [13,2,2,2,1,1]) (.four [14,2,2,1,1,1])) (.four [14,2,2,1,1,1]))
theorem cbb8_0182 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 15) 6 1) 2 4) 2 5) (upperCut (upperCut (fun _=>tri 8) 10 0) 4 2) bb8_0182=true := by decide +kernel
def bb8_0193 : Cover := (.four [8,5,3,3,2])
theorem cbb8_0193 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut startLo 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) 0 11) 9 0) bb8_0193=true := by decide +kernel
def bb8_0195 : Cover := (.four [7,4,3,3,2,2])
theorem cbb8_0195 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) 0 11) 1 7) bb8_0195=true := by decide +kernel
def bb8_0196 : Cover := (.fork 1 8 (.fork 0 9 (.four [8,5,2,2,2,2]) (.four [10,4,2,2,2,1])) (.four [9,5,2,2,2,1]))
theorem cbb8_0196 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 9 1) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) 0 11) bb8_0196=true := by decide +kernel
def bb8_0203 : Cover := (.fork 5 1 (.fork 1 10 (.four [12,5,1,1,1,1]) (.four [12,6,1,1,1])) (.four [12,5,1,1,1,1]))
theorem cbb8_0203 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) 0 12) 6 1) bb8_0203=true := by decide +kernel
def bb8_0208 : Cover := (.four [11,2,2,2,2,2])
theorem cbb8_0208 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 0 12) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) 0 12) bb8_0208=true := by decide +kernel
def bb8_0210 : Cover := (.four [13,4,2,2])
theorem cbb8_0210 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) 8 0) bb8_0210=true := by decide +kernel
def bb8_0211 : Cover := (.fork 9 0 (.four [13,2,2,2,2]) (.fork 1 5 (.four [11,2,2,2,2,2]) (.four [13,2,2,2,1,1])))
theorem cbb8_0211 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 0 12) 0 13) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 0 13) bb8_0211=true := by decide +kernel
def bb8_0217 : Cover := (.four [14,3,3,1])
theorem cbb8_0217 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) 7 0) bb8_0217=true := by decide +kernel
def bb8_0218 : Cover := (.fork 0 15 (.fork 6 1 (.four [14,3,1,1,1,1]) (.four [11,2,2,2,2,2])) (.four [12,2,2,2,2,1]))
theorem cbb8_0218 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 0 14) 7 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 2 4) bb8_0218=true := by decide +kernel
def bb8_0226 : Cover := (.four [7,5,5,2,2])
theorem cbb8_0226 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) 1 7) 9 0) bb8_0226=true := by decide +kernel
def bb8_0228 : Cover := (.fork 0 9 (.four [7,5,3,2,2,2]) (.fork 0 10 (.four [10,3,2,2,2,2]) (.four [11,3,2,2,2,1])))
theorem cbb8_0228 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) 1 7) 3 4) bb8_0228=true := by decide +kernel
def bb8_0233 : Cover := (.fork 0 8 (.four [6,5,4,2,2,2]) (.four [9,5,2,2,2,1]))
theorem cbb8_0233 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 9 1) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) 1 7) bb8_0233=true := by decide +kernel
def bb8_0237 : Cover := (.four [8,6,2,2,2,1])
theorem cbb8_0237 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) 3 4) bb8_0237=true := by decide +kernel
def bb8_0239 : Cover := (.four [8,7,2,2,1,1])
theorem cbb8_0239 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 1 8) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) 1 8) bb8_0239=true := by decide +kernel
def bb8_0240 : Cover := (.fork 5 1 (.fork 0 10 (.four [9,8,1,1,1,1]) (.four [11,8,1,1])) (.four [9,8,2,1,1]))
theorem cbb8_0240 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 1 8) 3 5) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 11) bb8_0240=true := by decide +kernel
def bb8_0247 : Cover := (.fork 1 7 (.four [12,2,2,2,2,1]) (.fork 6 0 (.four [12,8,1]) (.four [12,4,2,1,1,1])))
theorem cbb8_0247 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 13) 0 12) bb8_0247=true := by decide +kernel
def bb8_0252 : Cover := (.fork 7 0 (.four [13,5,3]) (.four [13,2,2,2,1,1]))
theorem cbb8_0252 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) 0 13) bb8_0252=true := by decide +kernel
def bb8_0255 : Cover := (.fork 6 0 (.four [14,5,2]) (.four [13,2,2,2,1,1]))
theorem cbb8_0255 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 5) 0 12) 0 14) (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 2 5) bb8_0255=true := by decide +kernel
def bb8_0261 : Cover := (.fork 7 1 (.four [7,6,5,1,1,1]) (.four [6,6,3,2,2,2]))
theorem cbb8_0261 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 4 3) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 9) 3 5) bb8_0261=true := by decide +kernel
def bb8_0265 : Cover := (.four [6,6,4,2,2,1])
theorem cbb8_0265 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 9) 4 4) bb8_0265=true := by decide +kernel
def bb8_0267 : Cover := (.four [6,6,5,2,1,1])
theorem cbb8_0267 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 3 6) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 9) 4 5) bb8_0267=true := by decide +kernel
def bb8_0268 : Cover := (.fork 0 7 (.fork 1 6 (.four [6,6,5,2,1,1]) (.four [7,7,5,1,1])) (.four [8,6,5,1,1]))
theorem cbb8_0268 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 3 6) 4 5) 4 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 9) bb8_0268=true := by decide +kernel
def bb8_0275 : Cover := (.four [10,4,2,2,2,1])
theorem cbb8_0275 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 11) 4 3) bb8_0275=true := by decide +kernel
def bb8_0278 : Cover := (.fork 4 4 (.four [10,6,2,1,1,1]) (.four [10,6,3,1,1]))
theorem cbb8_0278 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 0 10) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 11) 5 1) 0 10) bb8_0278=true := by decide +kernel
def bb8_0281 : Cover := (.fork 3 5 (.four [11,6,1,1,1,1]) (.four [11,6,3,1]))
theorem cbb8_0281 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 0 10) 4 4) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 11) 5 1) bb8_0281=true := by decide +kernel
def bb8_0284 : Cover := (.four [10,5,2,2,1,1])
theorem cbb8_0284 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 4 3) 2 6) 0 10) 4 4) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 10 0) 5 2) 1 7) 0 11) bb8_0284=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
