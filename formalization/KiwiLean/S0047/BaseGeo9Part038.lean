import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_5361 : Cover := (.four [11,4,2,2,2,2,2,1,1,1])
theorem cbb9_5361 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) 3 4) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) 11 1) bb9_5361=true := by decide +kernel
def bb9_5362 : Cover := (.fork 13 0 (.four [11,3,2,2,2,2,2,2,2]) (.four [7,2,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5362 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 3 3) 11 2) (upperCut (upperCut (fun _=>tri 9) 0 12) 4 2) bb9_5362=true := by decide +kernel
def bb9_5369 : Cover := (.fork 0 11 (.four [7,2,2,2,2,2,2,2,2,2,1,1,1]) (.four [9,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5369 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 1 7) 2 4) 6 2) 5 2) bb9_5369=true := by decide +kernel
def bb9_5372 : Cover := (.fork 11 1 (.fork 0 11 (.four [9,4,2,2,2,2,2,1,1,1,1,1]) (.four [10,4,2,2,2,2,2,1,1,1,1])) (.four [9,3,2,2,2,2,2,2,2,1,1]))
theorem cbb9_5372 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 1 7) 2 4) 6 2) bb9_5372=true := by decide +kernel
def bb9_5377 : Cover := (.fork 2 3 (.four [4,3,3,3,3,3,3,2,2,1,1]) (.four [6,4,3,3,3,3,2,2,1,1]))
theorem cbb9_5377 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) 6 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 1 7) 2 4) bb9_5377=true := by decide +kernel
def bb9_5380 : Cover := (.four [5,4,3,3,3,2,2,2,2,1,1])
theorem cbb9_5380 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) 2 5) (upperCut (upperCut (fun _=>tri 9) 0 12) 1 7) bb9_5380=true := by decide +kernel
def bb9_5383 : Cover := (.fork 3 3 (.fork 2 4 (.four [9,2,2,2,2,2,2,2,2,1,1,1]) (.four [11,3,2,2,2,2,2,2,1,1])) (.four [11,3,2,2,2,2,2,2,1,1]))
theorem cbb9_5383 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 5 2) 1 8) bb9_5383=true := by decide +kernel
def bb9_5388 : Cover := (.four [10,2,2,2,2,2,2,2,2,1,1])
theorem cbb9_5388 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) 1 8) 1 9) (upperCut (upperCut (fun _=>tri 9) 0 12) 5 2) bb9_5388=true := by decide +kernel
def bb9_5389 : Cover := (.four [4,4,3,3,3,3,2,2,2,1,1])
theorem cbb9_5389 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 9 2) 10 2) 4 3) 1 8) 5 3) (upperCut (fun _=>tri 9) 0 12) bb9_5389=true := by decide +kernel
def bb9_5396 : Cover := (.fork 11 1 (.fork 16 0 (.four [11,2,2,2,2,2,2,1,1,1,1,1]) (.four [7,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1])) (.four [7,2,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5396 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 15) 1 7) 2 3) bb9_5396=true := by decide +kernel
def bb9_5401 : Cover := (.fork 10 1 (.fork 9 1 (.four [11,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [11,2,2,2,2,2,1,1,1,1,1,1,1])) (.four [9,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5401 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 15) 1 7) bb9_5401=true := by decide +kernel
def bb9_5406 : Cover := (.fork 14 0 (.fork 11 1 (.four [13,2,2,2,2,2,2,1,1,1]) (.four [10,2,2,2,2,2,2,2,2,2])) (.four [6,2,2,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb9_5406 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 15) bb9_5406=true := by decide +kernel
def bb9_5414 : Cover := (.fork 10 1 (.fork 2 3 (.four [11,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [13,2,2,2,2,2,1,1,1,1,1])) (.four [10,2,2,2,2,2,2,2,2,1,1]))
theorem cbb9_5414 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 17) 0 16) 1 7) bb9_5414=true := by decide +kernel
def bb9_5419 : Cover := (.fork 2 3 (.four [10,2,2,2,2,2,2,2,1,1,1,1]) (.four [13,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5419 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 0 16) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 17) 0 16) bb9_5419=true := by decide +kernel
def bb9_5423 : Cover := (.fork 2 3 (.four [10,2,2,2,2,2,2,2,1,1,1,1]) (.four [13,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5423 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 0 16) 0 17) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 17) 1 7) bb9_5423=true := by decide +kernel
def bb9_5426 : Cover := (.fork 2 3 (.four [11,2,2,2,2,2,2,2,1,1,1]) (.four [14,2,2,2,2,2,2,1,1]))
theorem cbb9_5426 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 0 16) 0 17) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) 0 17) bb9_5426=true := by decide +kernel
def bb9_5429 : Cover := (.fork 0 19 (.fork 11 0 (.four [16,2,2,2,2,2,2]) (.four [11,2,2,2,2,2,2,2,1,1,1])) (.four [14,2,2,2,2,2,2,1,1]))
theorem cbb9_5429 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 0 16) 0 18) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 2 4) bb9_5429=true := by decide +kernel
def bb9_5438 : Cover := (.fork 10 1 (.four [11,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [10,2,2,2,2,2,2,2,2,1,1]))
theorem cbb9_5438 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) 1 7) 3 3) 0 13) bb9_5438=true := by decide +kernel
def bb9_5441 : Cover := (.fork 3 2 (.four [10,2,2,2,2,2,2,2,1,1,1,1]) (.four [11,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5441 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) 1 7) 3 3) bb9_5441=true := by decide +kernel
def bb9_5445 : Cover := (.fork 3 4 (.four [11,2,2,2,2,2,2,2,1,1,1]) (.four [13,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5445 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) 1 7) 0 13) bb9_5445=true := by decide +kernel
def bb9_5448 : Cover := (.fork 9 1 (.fork 2 6 (.four [14,3,2,2,2,1,1,1,1,1]) (.four [14,5,2,2,2,1,1,1])) (.four [14,2,2,2,2,2,2,1,1]))
theorem cbb9_5448 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) 3 4) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) 1 7) bb9_5448=true := by decide +kernel
def bb9_5454 : Cover := (.fork 12 0 (.four [13,3,2,2,2,2,2,2]) (.four [10,2,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_5454 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) 3 3) bb9_5454=true := by decide +kernel
def bb9_5457 : Cover := (.fork 3 4 (.four [13,2,2,2,2,2,2,1,1,1]) (.four [13,3,2,2,2,2,2,1,1]))
theorem cbb9_5457 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) 1 8) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) 0 14) bb9_5457=true := by decide +kernel
def bb9_5460 : Cover := (.fork 10 0 (.four [15,5,2,2,2,2]) (.four [11,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5460 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 2 5) 0 15) (upperCut (upperCut (fun _=>tri 9) 4 2) 1 8) bb9_5460=true := by decide +kernel
def bb9_5469 : Cover := (.fork 10 1 (.four [10,2,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [9,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5469 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) 1 10) 2 4) 0 13) 1 9) bb9_5469=true := by decide +kernel
def bb9_5472 : Cover := (.fork 10 1 (.four [11,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [10,2,2,2,2,2,2,2,2,1,1]))
theorem cbb9_5472 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) 1 10) 2 4) 0 13) bb9_5472=true := by decide +kernel
def bb9_5475 : Cover := (.fork 10 1 (.four [11,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [10,2,2,2,2,2,2,2,2,1,1]))
theorem cbb9_5475 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) 1 10) 2 4) bb9_5475=true := by decide +kernel
def bb9_5478 : Cover := (.fork 2 6 (.four [11,2,2,2,2,2,2,2,1,1,1]) (.four [13,3,2,2,2,2,2,1,1]))
theorem cbb9_5478 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) 1 10) bb9_5478=true := by decide +kernel
def bb9_5483 : Cover := (.fork 2 2 (.four [10,2,2,2,2,2,2,2,1,1,1,1]) (.four [11,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5483 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) 0 13) 2 3) bb9_5483=true := by decide +kernel
def bb9_5486 : Cover := (.fork 1 11 (.fork 2 5 (.four [13,2,2,2,2,2,2,1,1,1]) (.four [13,5,2,2,2,2,1,1])) (.four [13,3,2,2,2,2,2,1,1]))
theorem cbb9_5486 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 1 11) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) 0 13) bb9_5486=true := by decide +kernel
def bb9_5491 : Cover := (.fork 2 3 (.fork 2 2 (.four [11,2,2,2,2,2,2,2,1,1,1]) (.four [13,2,2,2,2,2,2,1,1,1])) (.four [14,2,2,2,2,2,2,1,1]))
theorem cbb9_5491 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 1 11) 0 14) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 3 2) bb9_5491=true := by decide +kernel
def bb9_5499 : Cover := (.fork 1 10 (.four [10,2,2,2,2,2,2,2,1,1,1,1]) (.four [13,2,2,2,2,2,2,1,1,1]))
theorem cbb9_5499 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 0 13) 3 3) 2 4) bb9_5499=true := by decide +kernel
def bb9_5503 : Cover := (.fork 1 10 (.fork 1 9 (.four [13,4,2,2,2,1,1,1,1,1]) (.four [13,5,2,2,2,1,1,1,1])) (.four [13,6,2,2,2,1,1,1]))
theorem cbb9_5503 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 0 13) 3 3) 9 1) bb9_5503=true := by decide +kernel
def bb9_5508 : Cover := (.four [13,3,2,2,2,2,2,1,1])
theorem cbb9_5508 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) 2 5) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 0 13) 3 3) bb9_5508=true := by decide +kernel
def bb9_5510 : Cover := (.fork 9 1 (.fork 1 10 (.four [13,4,2,2,2,1,1,1,1,1]) (.four [13,6,2,2,2,1,1,1])) (.four [13,3,2,2,2,2,2,1,1]))
theorem cbb9_5510 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 0 13) 2 5) bb9_5510=true := by decide +kernel
def bb9_5515 : Cover := (.four [13,5,2,2,2,2,1,1])
theorem cbb9_5515 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 13) 1 9) 3 3) 3 4) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 4 2) 0 14) 0 13) bb9_5515=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
