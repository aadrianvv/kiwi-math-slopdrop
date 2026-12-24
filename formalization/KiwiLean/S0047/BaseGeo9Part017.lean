import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_2428 : Cover := (.four [12,3,2,2,2,2,2,2,1])
theorem cbb9_2428 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 12 1) 1 6) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) 3 3) bb9_2428=true := by decide +kernel
def bb9_2430 : Cover := (.fork 2 4 (.fork 4 3 (.four [11,3,2,2,2,2,2,2,2]) (.four [12,4,2,2,2,2,2,1,1])) (.four [13,3,2,2,2,2,2,1,1]))
theorem cbb9_2430 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 12 1) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) 0 15) bb9_2430=true := by decide +kernel
def bb9_2435 : Cover := (.four [11,4,2,2,2,2,2,2,1])
theorem cbb9_2435 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 12 1) 3 4) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) bb9_2435=true := by decide +kernel
def bb9_2439 : Cover := (.fork 1 3 (.four [11,3,2,2,2,2,2,2,2]) (.fork 4 2 (.four [12,2,2,2,2,2,2,2,2]) (.four [12,3,2,2,2,2,2,2,1])))
theorem cbb9_2439 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 1 4) 0 20) 2 3) bb9_2439=true := by decide +kernel
def bb9_2444 : Cover := (.four [12,3,2,2,2,2,2,2,1])
theorem cbb9_2444 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 0 18) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 1 4) 0 20) bb9_2444=true := by decide +kernel
def bb9_2445 : Cover := (.fork 0 22 (.fork 9 1 (.four [15,3,2,2,2,1,1,1,1]) (.four [12,2,2,2,2,2,2,2,2])) (.four [13,2,2,2,2,2,2,2,1]))
theorem cbb9_2445 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 0 18) 0 21) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 1 4) bb9_2445=true := by decide +kernel
def bb9_2450 : Cover := (.fork 2 3 (.fork 9 1 (.four [15,3,2,2,2,1,1,1,1]) (.four [11,3,2,2,2,2,2,2,2])) (.four [12,3,2,2,2,2,2,2,1]))
theorem cbb9_2450 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 0 18) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) bb9_2450=true := by decide +kernel
def bb9_2460 : Cover := (.four [6,4,2,2,2,2,2,2,2,2,2])
theorem cbb9_2460 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 15 0) 0 9) 2 5) bb9_2460=true := by decide +kernel
def bb9_2462 : Cover := (.four [6,4,2,2,2,2,2,2,2,2,2])
theorem cbb9_2462 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 15 0) 0 9) 3 4) bb9_2462=true := by decide +kernel
def bb9_2464 : Cover := (.fork 0 7 (.kernel 3 [6,6,6,5,2,2,2,2,2,2,2,2,1,1] [7,6,6,5,3,3,2,2,2,2,2,2,2,2,2]) (.four [8,3,2,2,2,2,2,2,2,2,1]))
theorem cbb9_2464 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 2 6) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 15 0) 0 9) 3 5) bb9_2464=true := by decide +kernel
def bb9_2467 : Cover := (.fork 0 7 (.kernel 3 [6,6,6,6,2,2,2,2,2,2,2,1,1,1] [7,6,6,6,3,3,2,2,2,2,2,2,2,2,1]) (.four [8,4,2,2,2,2,2,2,2,1,1]))
theorem cbb9_2467 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 2 6) 3 5) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 15 0) 0 9) bb9_2467=true := by decide +kernel
def bb9_2470 : Cover := (.fork 12 1 (.four [10,3,2,2,2,2,2,2,1,1,1]) (.four [7,3,2,2,2,2,2,2,2,2,2]))
theorem cbb9_2470 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 15 0) bb9_2470=true := by decide +kernel
def bb9_2476 : Cover := (.four [6,5,2,2,2,2,2,2,2,1,1,1])
theorem cbb9_2476 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 13 1) 0 9) 5 2) bb9_2476=true := by decide +kernel
def bb9_2477 : Cover := (.fork 2 5 (.four [6,5,2,2,2,2,2,2,2,1,1,1]) (.fork 0 7 (.kernel 3 [6,6,6,3,3,3,2,2,2,2,1,1,1,1,1,1] [7,6,6,6,3,3,2,2,2,2,2,2,2,1,1,1]) (.four [8,4,2,2,2,2,2,2,1,1,1,1])))
theorem cbb9_2477 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 15 1) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 13 1) 0 9) bb9_2477=true := by decide +kernel
def bb9_2483 : Cover := (.fork 11 1 (.four [10,3,2,2,2,2,2,1,1,1,1,1]) (.four [8,3,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_2483 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 15 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 13 1) 0 10) bb9_2483=true := by decide +kernel
def bb9_2486 : Cover := (.fork 3 3 (.four [8,3,2,2,2,2,2,2,2,1,1,1]) (.fork 1 5 (.four [8,3,2,2,2,2,2,2,2,1,1,1]) (.four [9,3,2,2,2,2,2,2,1,1,1,1])))
theorem cbb9_2486 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 15 1) 0 10) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 13 1) bb9_2486=true := by decide +kernel
def bb9_2491 : Cover := (.four [5,3,2,2,2,2,2,2,2,2,2,2])
theorem cbb9_2491 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 15 1) 13 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) bb9_2491=true := by decide +kernel
def bb9_2495 : Cover := (.four [7,5,4,2,2,2,1,1,1,1,1,1])
theorem cbb9_2495 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 10 1) 2 5) 5 3) bb9_2495=true := by decide +kernel
def bb9_2497 : Cover := (.fork 0 9 (.four [6,5,5,2,2,2,1,1,1,1,1,1]) (.fork 0 10 (.four [9,5,2,2,2,2,1,1,1,1,1,1]) (.four [10,4,2,2,2,2,1,1,1,1,1,1])))
theorem cbb9_2497 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 10 1) 2 5) 1 5) bb9_2497=true := by decide +kernel
def bb9_2502 : Cover := (.four [6,6,4,2,2,2,1,1,1,1,1,1])
theorem cbb9_2502 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 5 4) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 10 1) 2 5) bb9_2502=true := by decide +kernel
def bb9_2503 : Cover := (.four [6,6,4,2,2,2,1,1,1,1,1,1])
theorem cbb9_2503 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 10 1) bb9_2503=true := by decide +kernel
def bb9_2505 : Cover := (.fork 0 7 (.kernel 3 [5,4,4,4,4,2,2,2,2,2,2,1,1,1] [7,5,5,5,5,5,2,2,2,2,2,2,2,2,2,2]) (.four [5,4,2,2,2,2,2,2,2,2,2,1]))
theorem cbb9_2505 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 1 5) bb9_2505=true := by decide +kernel
def bb9_2509 : Cover := (.four [5,4,2,2,2,2,2,2,2,2,2,1])
theorem cbb9_2509 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 10 2) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 3 4) bb9_2509=true := by decide +kernel
def bb9_2512 : Cover := (.fork 4 4 (.four [6,4,4,2,2,2,2,2,2,2]) (.fork 0 6 (.kernel 3 [6,6,5,5,5,2,2,2,2,2,2,1,1,1] [6,6,5,5,5,5,2,2,2,2,2,2,2,2]) (.four [7,6,2,2,2,2,2,2,2,1])))
theorem cbb9_2512 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 10 2) 1 6) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 2 5) 14 0) bb9_2512=true := by decide +kernel
def bb9_2517 : Cover := (.four [6,4,2,2,2,2,2,2,2,2,1,1])
theorem cbb9_2517 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 10 2) 1 6) 3 5) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 2 5) bb9_2517=true := by decide +kernel
def bb9_2518 : Cover := (.four [6,4,2,2,2,2,2,2,2,2,1,1])
theorem cbb9_2518 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 10 2) 1 6) 3 5) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) bb9_2518=true := by decide +kernel
def bb9_2524 : Cover := (.fork 2 3 (.four [6,2,2,2,2,2,2,2,2,2,2,2]) (.four [6,3,2,2,2,2,2,2,2,2,2,1]))
theorem cbb9_2524 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) 3 3) 4 2) 3 2) 1 5) bb9_2524=true := by decide +kernel
def bb9_2527 : Cover := (.fork 2 4 (.four [6,3,2,2,2,2,2,2,2,2,2,1]) (.fork 2 5 (.four [8,2,2,2,2,2,2,2,2,2,1,1]) (.four [9,2,2,2,2,2,2,2,2,1,1,1])))
theorem cbb9_2527 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) 3 3) 4 2) 3 2) bb9_2527=true := by decide +kernel
def bb9_2532 : Cover := (.fork 12 1 (.four [10,2,2,2,2,2,2,2,1,1,1,1]) (.four [6,2,2,2,2,2,2,2,2,2,2,2]))
theorem cbb9_2532 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) 3 3) 4 2) bb9_2532=true := by decide +kernel
def bb9_2536 : Cover := (.fork 11 1 (.four [11,2,2,2,2,2,2,1,1,1,1,1]) (.four [6,3,2,2,2,2,2,2,2,2,2,1]))
theorem cbb9_2536 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) 3 3) 5 2) bb9_2536=true := by decide +kernel
def bb9_2539 : Cover := (.fork 11 1 (.four [10,3,2,2,2,2,2,1,1,1,1,1]) (.four [6,3,2,2,2,2,2,2,2,2,2,1]))
theorem cbb9_2539 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 4 3) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) 3 3) bb9_2539=true := by decide +kernel
def bb9_2542 : Cover := (.fork 9 1 (.four [11,4,2,2,2,1,1,1,1,1,1,1]) (.four [6,4,2,2,2,2,2,2,2,2,1,1]))
theorem cbb9_2542 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 14) bb9_2542=true := by decide +kernel
def bb9_2548 : Cover := (.four [14,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_2548 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 9 1) 8 1) 4 2) bb9_2548=true := by decide +kernel
def bb9_2549 : Cover := (.fork 14 0 (.fork 0 16 (.four [14,4,2,2,1,1,1,1,1,1]) (.four [15,3,2,2,1,1,1,1,1,1])) (.four [13,3,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_2549 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 0 15) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 9 1) 8 1) bb9_2549=true := by decide +kernel
def bb9_2556 : Cover := (.four [12,3,2,2,2,1,1,1,1,1,1,1])
theorem cbb9_2556 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 0 15) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 9 1) 2 3) 0 18) bb9_2556=true := by decide +kernel
def bb9_2557 : Cover := (.fork 1 3 (.fork 0 20 (.four [12,3,2,2,2,1,1,1,1,1,1,1]) (.four [13,2,2,2,2,1,1,1,1,1,1,1])) (.four [13,2,2,2,2,1,1,1,1,1,1,1]))
theorem cbb9_2557 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 0 12) 0 15) 8 2) 0 19) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 9 1) 2 3) bb9_2557=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
