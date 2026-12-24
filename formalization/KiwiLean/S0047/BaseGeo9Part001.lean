import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0132 : Cover := (.four [12,12,4])
theorem cbb9_0132 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 2 6) 1 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) 7 0) bb9_0132=true := by decide +kernel
def bb9_0133 : Cover := (.fork 4 2 (.four [11,6,6,1,1,1,1,1]) (.four [9,6,6,3,3,1]))
theorem cbb9_0133 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 2 6) 7 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 3 4) bb9_0133=true := by decide +kernel
def bb9_0141 : Cover := (.fork 6 1 (.four [8,7,6,5,1,1]) (.four [8,6,5,5,2,2]))
theorem cbb9_0141 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 3 6) 0 10) 6 2) bb9_0141=true := by decide +kernel
def bb9_0144 : Cover := (.fork 0 9 (.fork 4 5 (.four [7,6,5,5,3,2]) (.four [6,6,6,6,3,1])) (.four [10,6,5,5,1,1]))
theorem cbb9_0144 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 3 6) 0 10) bb9_0144=true := by decide +kernel
def bb9_0149 : Cover := (.fork 8 0 (.four [11,6,5,5,1]) (.four [11,6,5,4,1,1]))
theorem cbb9_0149 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 3 6) bb9_0149=true := by decide +kernel
def bb9_0155 : Cover := (.fork 8 0 (.four [9,8,7,4]) (.four [8,7,7,4,1,1]))
theorem cbb9_0155 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 3 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 3 7) 4 5) bb9_0155=true := by decide +kernel
def bb9_0160 : Cover := (.fork 0 10 (.four [9,8,7,2,1,1]) (.fork 1 9 (.four [11,7,7,1,1,1]) (.four [11,10,5,1,1])))
theorem cbb9_0160 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 4 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 3 7) 4 6) 5 3) bb9_0160=true := by decide +kernel
def bb9_0165 : Cover := (.four [8,7,7,4,1,1])
theorem cbb9_0165 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 4 6) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 3 7) 4 6) bb9_0165=true := by decide +kernel
def bb9_0167 : Cover := (.four [7,7,7,5,1,1])
theorem cbb9_0167 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 4 6) 4 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 3 7) 1 8) bb9_0167=true := by decide +kernel
def bb9_0168 : Cover := (.fork 2 7 (.four [9,9,7,1,1,1]) (.fork 2 8 (.four [9,9,7,1,1,1]) (.four [9,9,8,1,1])))
theorem cbb9_0168 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 4 6) 4 7) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 3 7) bb9_0168=true := by decide +kernel
def bb9_0176 : Cover := (.four [9,8,8,1,1,1])
theorem cbb9_0176 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 4 4) 3 8) 4 3) bb9_0176=true := by decide +kernel
def bb9_0177 : Cover := (.fork 0 10 (.four [9,8,8,1,1,1]) (.fork 2 8 (.four [11,8,6,1,1,1]) (.four [11,9,6,1,1])))
theorem cbb9_0177 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 4 4) 3 8) bb9_0177=true := by decide +kernel
def bb9_0182 : Cover := (.fork 2 9 (.four [9,9,7,1,1,1]) (.fork 6 0 (.four [10,10,8]) (.four [10,10,5,1,1,1])))
theorem cbb9_0182 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 3 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 4 4) bb9_0182=true := by decide +kernel
def bb9_0189 : Cover := (.fork 4 6 (.four [9,8,8,1,1,1]) (.fork 1 8 (.four [8,8,8,2,1,1]) (.four [9,9,8,1,1])))
theorem cbb9_0189 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 2 8) 5 2) bb9_0189=true := by decide +kernel
def bb9_0194 : Cover := (.four [8,8,8,2,1,1])
theorem cbb9_0194 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 4 5) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 2 8) bb9_0194=true := by decide +kernel
def bb9_0197 : Cover := (.fork 0 10 (.fork 1 9 (.four [9,9,7,1,1,1]) (.four [10,10,7,1])) (.four [11,9,7,1]))
theorem cbb9_0197 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 4 5) 2 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 4 5) 5 1) bb9_0197=true := by decide +kernel
def bb9_0202 : Cover := (.four [9,9,8,1,1])
theorem cbb9_0202 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 4 5) 2 9) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) 4 5) bb9_0202=true := by decide +kernel
def bb9_0203 : Cover := (.four [9,9,8,1,1])
theorem cbb9_0203 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 3 8) 4 5) 2 9) 4 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 6 1) bb9_0203=true := by decide +kernel
def bb9_0208 : Cover := (.fork 4 6 (.four [7,7,7,5,1,1]) (.fork 2 7 (.four [7,7,7,5,1,1]) (.four [8,8,8,2,1,1])))
theorem cbb9_0208 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 1 8) 6 2) 0 9) 0 8) bb9_0208=true := by decide +kernel
def bb9_0213 : Cover := (.four [9,7,7,3,1,1])
theorem cbb9_0213 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 6 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 1 8) 6 2) 0 9) bb9_0213=true := by decide +kernel
def bb9_0214 : Cover := (.four [10,7,7,2,1,1])
theorem cbb9_0214 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 6 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 1 8) 6 2) bb9_0214=true := by decide +kernel
def bb9_0215 : Cover := (.four [7,7,7,5,1,1])
theorem cbb9_0215 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 6 2) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) 1 8) bb9_0215=true := by decide +kernel
def bb9_0216 : Cover := (.four [9,9,7,1,1,1])
theorem cbb9_0216 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 3 7) 6 2) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 0 11) bb9_0216=true := by decide +kernel
def bb9_0220 : Cover := (.four [12,6,5,5])
theorem cbb9_0220 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 3 5) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) 1 9) 8 0) bb9_0220=true := by decide +kernel
def bb9_0223 : Cover := (.four [12,6,5,3,1,1])
theorem cbb9_0223 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) 1 9) 0 12) 5 3) bb9_0223=true := by decide +kernel
def bb9_0224 : Cover := (.fork 1 7 (.fork 9 0 (.four [12,6,5,4,1]) (.four [12,5,5,4,1,1])) (.four [12,8,5,1,1,1]))
theorem cbb9_0224 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 8 1) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) 1 9) 0 12) bb9_0224=true := by decide +kernel
def bb9_0229 : Cover := (.four [13,5,5,3,1,1])
theorem cbb9_0229 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 8 1) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) 1 9) bb9_0229=true := by decide +kernel
def bb9_0231 : Cover := (.four [12,9,4,1,1,1])
theorem cbb9_0231 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) 3 5) bb9_0231=true := by decide +kernel
def bb9_0233 : Cover := (.fork 5 2 (.fork 8 0 (.four [12,10,5,1]) (.four [12,10,3,1,1,1])) (.four [12,10,3,1,1,1]))
theorem cbb9_0233 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 1 10) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) 0 12) bb9_0233=true := by decide +kernel
def bb9_0238 : Cover := (.fork 7 0 (.four [13,10,5]) (.four [13,9,3,1,1,1]))
theorem cbb9_0238 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 1 10) 3 6) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 2 7) bb9_0238=true := by decide +kernel
def bb9_0245 : Cover := (.four [12,8,5,1,1,1])
theorem cbb9_0245 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 3 5) 0 12) bb9_0245=true := by decide +kernel
def bb9_0247 : Cover := (.fork 2 9 (.four [13,9,3,1,1,1]) (.fork 2 10 (.four [13,10,2,1,1,1]) (.four [13,11,2,1,1])))
theorem cbb9_0247 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 3 5) 4 2) bb9_0247=true := by decide +kernel
def bb9_0252 : Cover := (.fork 7 0 (.four [13,9,6]) (.four [13,8,4,1,1,1]))
theorem cbb9_0252 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 0 13) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 3 5) bb9_0252=true := by decide +kernel
def bb9_0257 : Cover := (.four [12,9,4,1,1,1])
theorem cbb9_0257 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 4 2) 1 11) bb9_0257=true := by decide +kernel
def bb9_0259 : Cover := (.four [12,11,2,1,1,1])
theorem cbb9_0259 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 6) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 4 2) 2 9) bb9_0259=true := by decide +kernel
def bb9_0260 : Cover := (.fork 4 1 (.fork 1 12 (.four [12,12,2,1,1]) (.four [13,13,2])) (.four [12,12,3,1]))
theorem cbb9_0260 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 3 5) 0 12) 2 8) 3 6) 1 12) 2 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 10 0) 0 13) 4 3) 3 6) 4 2) bb9_0260=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
