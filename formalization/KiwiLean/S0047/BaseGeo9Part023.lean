import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3241 : Cover := (.fork 3 3 (.four [10,3,3,3,3,3,3]) (.four [8,4,4,4,3,3,2]))
theorem cbb9_3241 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) bb9_3241=true := by decide +kernel
def bb9_3247 : Cover := (.four [6,3,3,3,3,3,3,2,1,1])
theorem cbb9_3247 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 10 1) bb9_3247=true := by decide +kernel
def bb9_3251 : Cover := (.fork 3 4 (.four [6,4,3,3,3,3,3,3]) (.fork 0 7 (.kernel 4 [5,5,5,5,3,3,3,3,3,2,2,1] [7,5,5,5,5,3,3,3,3,3,3,3]) (.four [8,3,3,3,3,3,3,2])))
theorem cbb9_3251 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 1 5) 0 11) 0 9) bb9_3251=true := by decide +kernel
def bb9_3257 : Cover := (.fork 2 4 (.four [7,3,3,3,3,3,3,3]) (.four [8,3,3,3,3,3,3,2]))
theorem cbb9_3257 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 1 5) 0 11) 0 10) bb9_3257=true := by decide +kernel
def bb9_3260 : Cover := (.fork 9 2 (.four [10,3,3,3,3,2,2,2]) (.four [7,3,3,3,3,3,3,3]))
theorem cbb9_3260 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 0 10) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 1 5) 0 11) bb9_3260=true := by decide +kernel
def bb9_3264 : Cover := (.fork 3 3 (.fork 0 12 (.four [7,3,3,3,3,3,3,3]) (.four [8,3,3,3,3,3,3,2])) (.four [9,3,3,3,3,3,2,2]))
theorem cbb9_3264 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 1 5) 0 13) bb9_3264=true := by decide +kernel
def bb9_3269 : Cover := (.four [8,3,3,3,3,3,3,2])
theorem cbb9_3269 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 0 12) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 1 5) bb9_3269=true := by decide +kernel
def bb9_3271 : Cover := (.four [6,6,3,3,3,3,3,1])
theorem cbb9_3271 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 11 1) bb9_3271=true := by decide +kernel
def bb9_3273 : Cover := (.fork 2 5 (.kernel 3 [6,6,4,3,3,3,3,2,2,2,2,2] [8,6,5,5,5,3,3,3,3,3,3,3]) (.fork 4 3 (.kernel 3 [6,6,6,3,3,3,3,2,2,2,2,2] [8,6,6,6,3,3,3,3,3,3,3,3]) (.four [6,6,3,3,3,3,2,2])))
theorem cbb9_3273 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 1 6) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) 0 8) bb9_3273=true := by decide +kernel
def bb9_3278 : Cover := (.fork 2 4 (.fork 0 10 (.four [7,3,3,3,3,3,3,3]) (.four [9,3,3,3,3,3,2,2])) (.four [9,3,3,3,3,3,2,2]))
theorem cbb9_3278 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 10 2) 1 6) 11 2) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 5 3) bb9_3278=true := by decide +kernel
def bb9_3287 : Cover := (.fork 5 4 (.four [5,4,4,4,4,4,2,1]) (.fork 6 4 (.four [5,5,5,4,4,3,1,1]) (.four [5,5,5,5,4,2,1,1])))
theorem cbb9_3287 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) 0 9) 0 7) bb9_3287=true := by decide +kernel
def bb9_3293 : Cover := (.fork 4 4 (.four [7,4,4,4,4,3,1,1]) (.four [7,5,5,4,3,2,1,1]))
theorem cbb9_3293 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) 0 9) 0 8) bb9_3293=true := by decide +kernel
def bb9_3296 : Cover := (.fork 8 2 (.four [8,5,5,4,2,2,1,1]) (.four [7,4,4,4,4,3,1,1]))
theorem cbb9_3296 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 0 8) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) 0 9) bb9_3296=true := by decide +kernel
def bb9_3301 : Cover := (.fork 3 4 (.four [7,4,4,4,4,3,1,1]) (.four [8,5,4,4,3,2,1,1]))
theorem cbb9_3301 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) 0 11) 0 10) bb9_3301=true := by decide +kernel
def bb9_3304 : Cover := (.fork 6 3 (.fork 3 4 (.four [10,4,3,3,3,3,1,1]) (.four [11,5,3,3,2,2,1,1])) (.four [9,4,4,4,3,2,1,1]))
theorem cbb9_3304 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 0 10) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) 0 11) bb9_3304=true := by decide +kernel
def bb9_3309 : Cover := (.four [9,4,4,4,3,2,1,1])
theorem cbb9_3309 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 0 10) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 10 1) bb9_3309=true := by decide +kernel
def bb9_3313 : Cover := (.fork 9 2 (.four [5,5,5,5,3,2,2,1]) (.kernel 4 [5,5,4,4,4,4,3,3,3,3,2,1] [7,5,5,5,5,5,4,3,3,3,3,1]))
theorem cbb9_3313 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 11 1) 0 7) 7 3) bb9_3313=true := by decide +kernel
def bb9_3317 : Cover := (.kernel 4 [4,4,4,4,4,4,4,4,3,2,2,1] [7,5,4,4,4,4,4,4,4,4,4,1])
theorem cbb9_3317 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) 7 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 11 1) 0 7) 2 4) bb9_3317=true := by decide +kernel
def bb9_3318 : Cover := (.fork 0 5 (.fork 9 2 (.four [5,5,5,4,4,2,2,1]) (.kernel 4 [5,5,5,4,4,4,4,4,3,3,2,1] [5,5,5,5,4,4,4,4,4,3,3,1])) (.kernel 4 [6,5,5,4,4,4,4,4,2,2,2,1] [7,5,5,5,5,4,4,4,4,3,2,1]))
theorem cbb9_3318 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) 7 4) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 11 1) 0 7) bb9_3318=true := by decide +kernel
def bb9_3324 : Cover := (.fork 0 9 (.fork 0 8 (.four [7,5,3,3,3,3,3,1]) (.four [8,4,3,3,3,3,3,1])) (.four [9,4,3,3,3,3,2,1]))
theorem cbb9_3324 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 11 1) 6 3) bb9_3324=true := by decide +kernel
def bb9_3329 : Cover := (.four [5,4,4,4,4,3,3,1])
theorem cbb9_3329 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) 0 8) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 11 1) bb9_3329=true := by decide +kernel
def bb9_3331 : Cover := (.fork 0 7 (.kernel 4 [4,4,4,4,4,4,3,3,3,2,2,2] [7,5,4,4,4,4,4,4,4,4,3,3]) (.four [5,4,4,4,3,3,3,2]))
theorem cbb9_3331 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) 2 4) bb9_3331=true := by decide +kernel
def bb9_3334 : Cover := (.fork 8 2 (.four [5,5,5,4,3,2,2,2]) (.kernel 3 [5,5,5,4,4,4,3,3,3,2,2,2] [8,5,5,5,5,5,4,4,4,3,3,3]))
theorem cbb9_3334 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 10 2) 11 2) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 1 5) bb9_3334=true := by decide +kernel
def bb9_3339 : Cover := (.four [4,4,4,4,4,3,3,2])
theorem cbb9_3339 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 0 7) 4 4) bb9_3339=true := by decide +kernel
def bb9_3340 : Cover := (.fork 5 4 (.four [6,4,4,4,3,3,2,2]) (.fork 7 2 (.four [6,6,5,3,2,2,2,2]) (.four [6,5,5,4,3,2,2,1])))
theorem cbb9_3340 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 1 6) 4 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) 0 7) bb9_3340=true := by decide +kernel
def bb9_3345 : Cover := (.fork 3 4 (.four [5,4,4,4,4,3,2,2]) (.fork 4 4 (.four [7,4,4,4,3,2,2,2]) (.four [6,5,5,4,3,2,2,1])))
theorem cbb9_3345 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 5 4) 1 6) 0 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 12 0) bb9_3345=true := by decide +kernel
def bb9_3354 : Cover := (.fork 12 1 (.four [5,4,3,3,3,3,3,3,1]) (.kernel 3 [4,4,3,3,3,3,3,2,2,2,2,2,2] [8,6,4,4,4,4,3,3,3,3,3,3,3]))
theorem cbb9_3354 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) 2 4) 6 3) bb9_3354=true := by decide +kernel
def bb9_3359 : Cover := (.four [6,4,4,4,4,2,2,1,1])
theorem cbb9_3359 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) 2 4) 11 1) 9 2) bb9_3359=true := by decide +kernel
def bb9_3360 : Cover := (.fork 1 4 (.kernel 4 [4,4,4,4,4,4,4,3,3,3,1,1,1] [8,4,4,4,4,4,4,4,4,4,3,1,1]) (.fork 10 1 (.four [5,4,4,4,4,4,1,1,1]) (.kernel 3 [5,5,4,4,4,4,4,3,3,3,2,1,1] [7,6,4,4,4,4,4,4,4,3,3,1,1])))
theorem cbb9_3360 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 6 4) 9 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) 2 4) 11 1) bb9_3360=true := by decide +kernel
def bb9_3365 : Cover := (.kernel 3 [4,4,4,4,4,4,4,2,2,2,2,2,1] [8,6,4,4,4,4,4,4,4,4,3,3,2])
theorem cbb9_3365 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 6 4) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) 2 4) bb9_3365=true := by decide +kernel
def bb9_3368 : Cover := (.fork 0 7 (.four [5,5,4,4,4,3,1,1,1]) (.four [7,4,4,4,3,3,1,1,1]))
theorem cbb9_3368 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) 11 1) 10 1) bb9_3368=true := by decide +kernel
def bb9_3371 : Cover := (.fork 9 2 (.kernel 3 [5,5,5,4,3,3,3,2,2,2,2,1,1] [8,6,6,4,4,4,4,4,4,2,2,1,1]) (.kernel 3 [5,5,5,3,3,3,3,3,3,3,2,1,1] [8,6,6,4,4,4,4,4,3,3,3,1,1]))
theorem cbb9_3371 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 2 5) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) 11 1) bb9_3371=true := by decide +kernel
def bb9_3374 : Cover := (.kernel 3 [5,5,5,3,3,3,3,2,2,2,2,2,1] [8,6,6,4,4,4,4,4,3,3,3,3,3])
theorem cbb9_3374 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 2 5) 11 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 3 4) bb9_3374=true := by decide +kernel
def bb9_3378 : Cover := (.fork 5 4 (.four [5,5,4,4,4,3,1,1,1]) (.fork 6 4 (.four [5,5,5,4,3,3,1,1,1]) (.four [5,5,5,5,3,2,1,1,1])))
theorem cbb9_3378 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 0 6) 10 1) 2 5) bb9_3378=true := by decide +kernel
def bb9_3383 : Cover := (.fork 3 5 (.four [5,5,5,4,3,3,1,1,1]) (.four [6,5,4,4,3,3,1,1,1]))
theorem cbb9_3383 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 0 6) 10 1) bb9_3383=true := by decide +kernel
def bb9_3386 : Cover := (.fork 8 2 (.fork 7 2 (.four [5,5,5,3,2,2,2,2,2]) (.four [5,5,4,4,2,2,2,2,2])) (.kernel 3 [5,5,5,5,3,3,3,3,3,2,2,1,1] [6,6,6,6,5,5,4,4,3,3,3,3,2]))
theorem cbb9_3386 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 11 1) 12 1) 3 5) 10 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 0 8) 0 6) bb9_3386=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
