import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_2146 : Cover := (.four [9,7,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2146 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 4 2) 18 0) bb9_2146=true := by decide +kernel
def bb9_2147 : Cover := (.fork 0 9 (.fork 2 6 (.four [8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2147 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 18 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 4 2) bb9_2147=true := by decide +kernel
def bb9_2155 : Cover := (.fork 0 10 (.four [8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,4,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2155 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 2 6) 2 5) 5 2) bb9_2155=true := by decide +kernel
def bb9_2158 : Cover := (.fork 0 10 (.four [8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,5,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2158 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 2 6) 2 5) bb9_2158=true := by decide +kernel
def bb9_2162 : Cover := (.fork 0 10 (.four [8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,5,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2162 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 2 6) 5 2) bb9_2162=true := by decide +kernel
def bb9_2165 : Cover := (.fork 0 10 (.four [8,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,6,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2165 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) 2 6) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 2 6) bb9_2165=true := by decide +kernel
def bb9_2170 : Cover := (.fork 0 10 (.four [8,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,6,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2170 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 2 7) 5 2) bb9_2170=true := by decide +kernel
def bb9_2173 : Cover := (.fork 1 8 (.four [8,7,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,8,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2173 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) 2 7) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 2 7) bb9_2173=true := by decide +kernel
def bb9_2176 : Cover := (.fork 15 0 (.four [9,8,3,1,1,1,1,1,1,1,1]) (.four [8,7,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2176 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) 2 7) 2 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) bb9_2176=true := by decide +kernel
def bb9_2182 : Cover := (.fork 2 6 (.fork 2 5 (.four [12,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [12,3,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [12,4,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2182 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 3 2) 0 13) 0 12) bb9_2182=true := by decide +kernel
def bb9_2187 : Cover := (.fork 1 9 (.fork 1 8 (.four [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,3,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [13,4,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2187 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 3 2) 0 13) bb9_2187=true := by decide +kernel
def bb9_2192 : Cover := (.four [14,2,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2192 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 0 12) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 3 2) bb9_2192=true := by decide +kernel
def bb9_2194 : Cover := (.fork 0 13 (.fork 15 0 (.four [12,7,1,1,1,1,1,1,1,1,1]) (.four [12,3,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [14,3,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2194 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 0 12) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 4 2) bb9_2194=true := by decide +kernel
def bb9_2199 : Cover := (.four [12,4,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2199 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 0 12) 3 3) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) bb9_2199=true := by decide +kernel
def bb9_2201 : Cover := (.four [9,8,3,1,1,1,1,1,1,1,1])
theorem cbb9_2201 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 15 0) bb9_2201=true := by decide +kernel
def bb9_2204 : Cover := (.fork 0 10 (.fork 2 6 (.four [8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [11,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2204 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 1 8) 4 2) bb9_2204=true := by decide +kernel
def bb9_2210 : Cover := (.fork 0 8 (.fork 2 6 (.four [8,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,5,3,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [9,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2210 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 1 8) 0 9) bb9_2210=true := by decide +kernel
def bb9_2215 : Cover := (.four [10,3,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2215 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) 4 3) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 1 8) bb9_2215=true := by decide +kernel
def bb9_2218 : Cover := (.fork 2 6 (.fork 2 5 (.four [8,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [9,5,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2218 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 0 10) 0 9) bb9_2218=true := by decide +kernel
def bb9_2223 : Cover := (.four [9,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2223 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) 1 9) 0 10) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 0 10) bb9_2223=true := by decide +kernel
def bb9_2224 : Cover := (.four [11,3,2,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2224 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) 1 9) 0 11) (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) bb9_2224=true := by decide +kernel
def bb9_2228 : Cover := (.four [8,8,4,1,1,1,1,1,1,1,1])
theorem cbb9_2228 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 15 0) bb9_2228=true := by decide +kernel
def bb9_2233 : Cover := (.fork 2 5 (.four [8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2233 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 1 8) 0 9) 0 8) 4 3) bb9_2233=true := by decide +kernel
def bb9_2236 : Cover := (.fork 2 5 (.four [8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,7,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2236 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 1 8) 0 9) 0 8) bb9_2236=true := by decide +kernel
def bb9_2239 : Cover := (.fork 2 5 (.fork 2 4 (.four [8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [9,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2239 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 1 8) 0 9) bb9_2239=true := by decide +kernel
def bb9_2245 : Cover := (.fork 0 11 (.fork 0 10 (.four [9,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [12,3,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2245 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 1 8) 2 4) bb9_2245=true := by decide +kernel
def bb9_2250 : Cover := (.four [10,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2250 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) 0 10) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 1 8) bb9_2250=true := by decide +kernel
def bb9_2252 : Cover := (.fork 0 10 (.fork 4 3 (.four [9,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,6,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [11,4,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2252 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 2 4) bb9_2252=true := by decide +kernel
def bb9_2257 : Cover := (.four [9,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2257 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) 1 9) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) bb9_2257=true := by decide +kernel
def bb9_2260 : Cover := (.four [8,8,4,1,1,1,1,1,1,1,1])
theorem cbb9_2260 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 0 9) 15 0) bb9_2260=true := by decide +kernel
def bb9_2263 : Cover := (.fork 5 2 (.fork 4 3 (.four [8,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,7,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [8,7,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2263 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 3 5) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 0 9) 0 8) 2 6) bb9_2263=true := by decide +kernel
def bb9_2268 : Cover := (.four [8,7,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2268 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 3 5) 15 1) 2 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 0 9) 0 8) bb9_2268=true := by decide +kernel
def bb9_2269 : Cover := (.four [9,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2269 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 3 5) 15 1) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 0 9) bb9_2269=true := by decide +kernel
def bb9_2270 : Cover := (.fork 14 0 (.four [10,8,3,1,1,1,1,1,1,1]) (.four [10,5,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2270 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 3 5) 0 10) (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) bb9_2270=true := by decide +kernel
def bb9_2277 : Cover := (.fork 18 0 (.four [8,7,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2277 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) 1 8) 0 10) bb9_2277=true := by decide +kernel
def bb9_2281 : Cover := (.fork 0 11 (.fork 3 4 (.four [11,3,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,5,2,1,1,1,1,1,1,1,1,1,1])) (.four [12,3,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2281 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) 1 8) 0 12) bb9_2281=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
