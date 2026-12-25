import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_2286 : Cover := (.four [13,3,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2286 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 0 11) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) 1 8) bb9_2286=true := by decide +kernel
def bb9_2290 : Cover := (.fork 3 4 (.four [9,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,6,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2290 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) 1 9) 0 10) 0 9) bb9_2290=true := by decide +kernel
def bb9_2293 : Cover := (.fork 3 4 (.four [10,4,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,6,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2293 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 1 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) 1 9) 0 10) bb9_2293=true := by decide +kernel
def bb9_2296 : Cover := (.four [11,4,2,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2296 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 1 9) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) 1 9) bb9_2296=true := by decide +kernel
def bb9_2297 : Cover := (.four [10,5,2,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2297 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 1 9) 1 10) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) bb9_2297=true := by decide +kernel
def bb9_2300 : Cover := (.fork 16 0 (.four [8,8,3,1,1,1,1,1,1,1,1,1]) (.four [8,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2300 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 0 9) 6 2) bb9_2300=true := by decide +kernel
def bb9_2303 : Cover := (.fork 15 0 (.four [8,8,4,1,1,1,1,1,1,1,1]) (.four [8,4,4,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2303 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 5 3) 6 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 0 9) bb9_2303=true := by decide +kernel
def bb9_2306 : Cover := (.four [9,4,4,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2306 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 5 3) 0 10) (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) bb9_2306=true := by decide +kernel
def bb9_2308 : Cover := (.fork 0 9 (.fork 15 0 (.four [8,8,4,1,1,1,1,1,1,1,1]) (.four [8,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,4,3,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2308 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 2 6) (upperCut (upperCut (fun _=>tri 9) 7 1) 2 6) bb9_2308=true := by decide +kernel
def bb9_2313 : Cover := (.fork 14 0 (.four [8,8,5,1,1,1,1,1,1,1]) (.four [8,5,3,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2313 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 2 6) 2 7) (upperCut (fun _=>tri 9) 7 1) bb9_2313=true := by decide +kernel
def bb9_2324 : Cover := (.fork 0 13 (.fork 0 11 (.four [7,6,5,5,3,2]) (.four [12,5,5,2,2,2])) (.four [14,5,3,2,2,2]))
theorem cbb9_2324 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 7 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) 10 0) 0 15) bb9_2324=true := by decide +kernel
def bb9_2329 : Cover := (.fork 3 4 (.four [16,4,2,2,2,2]) (.four [15,5,2,2,2,2]))
theorem cbb9_2329 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) 10 0) bb9_2329=true := by decide +kernel
def bb9_2334 : Cover := (.four [9,5,4,3,2,2,2,1])
theorem cbb9_2334 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) 0 14) 4 4) bb9_2334=true := by decide +kernel
def bb9_2336 : Cover := (.fork 0 11 (.four [7,6,5,5,3,1,1]) (.four [12,5,5,2,2,1,1]))
theorem cbb9_2336 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 10 1) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) 0 14) 9 1) bb9_2336=true := by decide +kernel
def bb9_2340 : Cover := (.four [8,5,5,4,2,2,2])
theorem cbb9_2340 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 10 1) 4 5) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) 0 14) 5 3) bb9_2340=true := by decide +kernel
def bb9_2341 : Cover := (.fork 5 4 (.four [7,5,5,5,2,2,2]) (.fork 0 8 (.four [6,6,6,4,2,2,2]) (.four [9,5,5,3,2,2,2])))
theorem cbb9_2341 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 10 1) 4 5) 9 2) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) 0 14) bb9_2341=true := by decide +kernel
def bb9_2346 : Cover := (.four [14,4,2,2,2,2,2])
theorem cbb9_2346 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 10 1) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) bb9_2346=true := by decide +kernel
def bb9_2348 : Cover := (.fork 3 3 (.four [15,3,2,2,2,2,2]) (.four [14,4,2,2,2,2,2]))
theorem cbb9_2348 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 0 19) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 21) bb9_2348=true := by decide +kernel
def bb9_2352 : Cover := (.four [15,3,2,2,2,2,2])
theorem cbb9_2352 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 0 19) 0 22) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 23) bb9_2352=true := by decide +kernel
def bb9_2354 : Cover := (.fork 3 2 (.four [20,2,2,2,2]) (.four [19,3,2,2,2]))
theorem cbb9_2354 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 0 19) 0 22) 0 24) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 9 0) bb9_2354=true := by decide +kernel
def bb9_2358 : Cover := (.fork 10 0 (.fork 0 25 (.four [19,3,2,2,1,1]) (.four [20,2,2,2,1,1])) (.four [19,2,2,2,1,1,1]))
theorem cbb9_2358 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 0 19) 0 22) 0 24) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 8 1) bb9_2358=true := by decide +kernel
def bb9_2363 : Cover := (.four [16,2,2,2,2,2,2])
theorem cbb9_2363 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 0 19) 0 22) 0 24) 9 1) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) bb9_2363=true := by decide +kernel
def bb9_2368 : Cover := (.fork 0 8 (.fork 0 7 (.four [6,6,5,3,2,2,2,1,1]) (.four [8,5,5,2,2,2,2,1,1])) (.four [9,5,4,2,2,2,2,1,1]))
theorem cbb9_2368 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 0 11) 0 9) 11 1) bb9_2368=true := by decide +kernel
def bb9_2373 : Cover := (.four [6,5,4,3,2,2,2,2,2])
theorem cbb9_2373 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 0 11) 0 9) bb9_2373=true := by decide +kernel
def bb9_2375 : Cover := (.fork 11 1 (.four [10,5,3,2,2,2,2,1,1]) (.four [10,4,2,2,2,2,2,2,2]))
theorem cbb9_2375 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 0 11) 2 5) bb9_2375=true := by decide +kernel
def bb9_2379 : Cover := (.fork 10 1 (.four [10,6,3,2,2,2,1,1,1]) (.four [10,4,2,2,2,2,2,2,2]))
theorem cbb9_2379 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 10) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 0 11) 0 10) bb9_2379=true := by decide +kernel
def bb9_2382 : Cover := (.fork 5 2 (.fork 4 3 (.four [11,3,2,2,2,2,2,2,2]) (.four [11,4,2,2,2,2,2,2,1])) (.four [11,4,2,2,2,2,2,2,1]))
theorem cbb9_2382 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 10) 2 6) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 0 11) bb9_2382=true := by decide +kernel
def bb9_2389 : Cover := (.fork 0 13 (.four [12,2,2,2,2,2,2,2,2]) (.fork 11 1 (.four [14,2,2,2,2,2,2,1,1]) (.four [12,2,2,2,2,2,2,2,2])))
theorem cbb9_2389 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 5 2) 3 4) bb9_2389=true := by decide +kernel
def bb9_2394 : Cover := (.fork 12 0 (.four [12,4,2,2,2,2,2,2]) (.fork 9 1 (.four [12,5,3,2,2,1,1,1,1]) (.four [12,2,2,2,2,2,2,2,2])))
theorem cbb9_2394 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 5 2) bb9_2394=true := by decide +kernel
def bb9_2400 : Cover := (.fork 3 4 (.four [12,4,2,2,2,2,2,2]) (.four [11,5,2,2,2,2,2,2]))
theorem cbb9_2400 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 12 0) bb9_2400=true := by decide +kernel
def bb9_2405 : Cover := (.four [10,4,2,2,2,2,2,2,2])
theorem cbb9_2405 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) 5 3) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 1 5) 2 4) bb9_2405=true := by decide +kernel
def bb9_2406 : Cover := (.fork 3 4 (.fork 4 3 (.four [11,3,2,2,2,2,2,2,2]) (.four [12,4,2,2,2,2,2,1,1])) (.four [12,4,2,2,2,2,2,1,1]))
theorem cbb9_2406 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) 5 3) 12 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 1 5) bb9_2406=true := by decide +kernel
def bb9_2411 : Cover := (.fork 9 1 (.four [12,6,2,2,2,1,1,1,1]) (.four [10,4,2,2,2,2,2,2,2]))
theorem cbb9_2411 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) 5 3) 12 1) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) bb9_2411=true := by decide +kernel
def bb9_2416 : Cover := (.four [12,4,2,2,2,2,2,2])
theorem cbb9_2416 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) 12 0) bb9_2416=true := by decide +kernel
def bb9_2419 : Cover := (.fork 11 1 (.four [13,3,2,2,2,2,2,1,1]) (.four [11,3,2,2,2,2,2,2,2]))
theorem cbb9_2419 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) 3 3) 1 5) bb9_2419=true := by decide +kernel
def bb9_2423 : Cover := (.fork 2 3 (.four [11,3,2,2,2,2,2,2,2]) (.fork 4 2 (.four [12,2,2,2,2,2,2,2,2]) (.four [13,3,2,2,2,2,2,1,1])))
theorem cbb9_2423 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 12 1) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) 3 3) 2 4) bb9_2423=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
