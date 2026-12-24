import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_3094 : Cover := (.kernel 2 [6,4,4,4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] [6,4,4,4,4,4,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb9_3094 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 3 4) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 1 4) 0 6) bb9_3094=true := by decide +kernel
def bb9_3095 : Cover := (.fork 0 7 (.kernel 2 [7,4,4,4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] [7,4,4,4,4,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.fork 4 2 (.four [3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1])))
theorem cbb9_3095 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 3 4) 0 6) 0 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 1 4) bb9_3095=true := by decide +kernel
def bb9_3101 : Cover := (.fork 2 4 (.fork 0 6 (.kernel 2 [5,5,4,4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] [6,6,4,4,4,4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1])) (.kernel 2 [5,5,5,4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] [8,6,6,5,4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_3101 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 3 4) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 11 1) bb9_3101=true := by decide +kernel
def bb9_3106 : Cover := (.kernel 2 [5,5,4,4,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] [8,6,5,5,4,3,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1])
theorem cbb9_3106 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 19 1) 3 3) 2 4) 3 4) 1 5) 11 2) (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) bb9_3106=true := by decide +kernel
def bb9_3115 : Cover := (.four [6,5,4,4,4,4,1])
theorem cbb9_3115 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) 10 1) 9 2) bb9_3115=true := by decide +kernel
def bb9_3116 : Cover := (.fork 1 5 (.four [5,4,4,4,4,4,3]) (.fork 0 7 (.four [6,5,4,4,4,4,1]) (.four [8,4,4,4,4,3,1])))
theorem cbb9_3116 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 9 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) 10 1) bb9_3116=true := by decide +kernel
def bb9_3123 : Cover := (.fork 10 2 (.four [5,5,4,4,4,4,2]) (.fork 2 4 (.four [4,4,4,4,4,4,4]) (.four [5,5,4,4,4,3,3])))
theorem cbb9_3123 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 10 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) 0 7) 0 6) bb9_3123=true := by decide +kernel
def bb9_3128 : Cover := (.fork 1 5 (.kernel 4 [7,4,4,4,4,4,3,3,3,2,2] [7,5,5,5,4,4,4,4,4,4,3]) (.four [6,4,4,4,4,3,3]))
theorem cbb9_3128 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 10 2) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) 0 7) bb9_3128=true := by decide +kernel
def bb9_3132 : Cover := (.fork 1 5 (.four [6,4,4,4,4,3,3]) (.four [7,4,4,4,3,3,3]))
theorem cbb9_3132 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 10 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) 0 8) bb9_3132=true := by decide +kernel
def bb9_3135 : Cover := (.fork 9 2 (.four [8,4,4,4,4,2,2]) (.four [7,4,4,4,3,3,3]))
theorem cbb9_3135 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 10 2) 0 8) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 0 9) bb9_3135=true := by decide +kernel
def bb9_3140 : Cover := (.fork 7 3 (.four [8,4,4,3,3,3,3]) (.four [7,4,4,4,4,3,2]))
theorem cbb9_3140 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 1 5) 0 10) bb9_3140=true := by decide +kernel
def bb9_3143 : Cover := (.fork 6 3 (.four [9,4,3,3,3,3,3]) (.four [7,4,4,4,4,3,2]))
theorem cbb9_3143 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 10) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) 1 5) bb9_3143=true := by decide +kernel
def bb9_3146 : Cover := (.fork 6 3 (.four [9,4,3,3,3,3,3]) (.four [7,4,4,4,4,3,2]))
theorem cbb9_3146 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 10) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 4 4) bb9_3146=true := by decide +kernel
def bb9_3151 : Cover := (.fork 7 3 (.four [6,5,5,5,4,3]) (.fork 6 4 (.four [5,5,5,5,4,4]) (.four [5,5,5,5,5,3])))
theorem cbb9_3151 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 10 0) 1 5) bb9_3151=true := by decide +kernel
def bb9_3156 : Cover := (.four [6,5,5,5,4,3])
theorem cbb9_3156 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 4 5) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 10 0) bb9_3156=true := by decide +kernel
def bb9_3158 : Cover := (.four [5,5,4,4,4,3,3])
theorem cbb9_3158 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 4 5) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 5 4) bb9_3158=true := by decide +kernel
def bb9_3160 : Cover := (.four [5,5,5,5,5,2,1])
theorem cbb9_3160 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 4 5) 10 1) 5 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) 9 1) bb9_3160=true := by decide +kernel
def bb9_3161 : Cover := (.fork 0 6 (.fork 10 1 (.four [5,5,5,5,4,3,1]) (.four [5,5,5,4,3,3,3])) (.four [6,5,5,4,3,3,2]))
theorem cbb9_3161 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 4 5) 10 1) 5 5) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 2 5) bb9_3161=true := by decide +kernel
def bb9_3167 : Cover := (.four [6,6,4,3,3,3,3])
theorem cbb9_3167 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 6 3) bb9_3167=true := by decide +kernel
def bb9_3171 : Cover := (.fork 10 0 (.four [6,6,6,4,3,3]) (.four [6,6,5,3,3,3,2]))
theorem cbb9_3171 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 0 7) 0 6) 7 3) bb9_3171=true := by decide +kernel
def bb9_3175 : Cover := (.fork 9 1 (.four [6,6,5,5,4,1,1]) (.four [6,5,4,4,4,3,2]))
theorem cbb9_3175 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) 7 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 0 7) 0 6) 3 5) bb9_3175=true := by decide +kernel
def bb9_3178 : Cover := (.fork 5 4 (.four [6,6,5,4,4,2,1]) (.four [6,6,6,5,3,1,1]))
theorem cbb9_3178 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) 7 4) 3 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 0 7) 0 6) bb9_3178=true := by decide +kernel
def bb9_3181 : Cover := (.fork 5 4 (.four [7,4,4,4,4,3,2]) (.fork 8 1 (.four [7,6,6,5,2,1,1]) (.four [7,6,5,4,3,2,1])))
theorem cbb9_3181 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 0 7) bb9_3181=true := by decide +kernel
def bb9_3187 : Cover := (.fork 5 4 (.four [8,6,6,4,2,1,1]) (.four [8,6,6,5,1,1,1]))
theorem cbb9_3187 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) 8 1) bb9_3187=true := by decide +kernel
def bb9_3190 : Cover := (.fork 0 8 (.fork 4 4 (.four [7,4,4,4,4,3,2]) (.four [8,5,5,4,3,2,1])) (.four [6,5,5,4,4,2,2]))
theorem cbb9_3190 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 2 6) 6 4) 0 8) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 11) bb9_3190=true := by decide +kernel
def bb9_3198 : Cover := (.fork 6 3 (.four [12,4,4,3,3,1,1]) (.four [10,4,4,4,4,1,1]))
theorem cbb9_3198 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 14) 3 4) 9 1) bb9_3198=true := by decide +kernel
def bb9_3202 : Cover := (.fork 1 5 (.fork 0 13 (.four [10,4,4,4,2,2,2]) (.four [11,4,4,3,2,2,2])) (.four [11,4,4,3,2,2,2]))
theorem cbb9_3202 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 14) 3 4) 8 2) bb9_3202=true := by decide +kernel
def bb9_3208 : Cover := (.fork 4 3 (.four [12,3,3,3,3,2,2]) (.four [9,4,4,4,3,2,2]))
theorem cbb9_3208 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 9 2) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 14) 3 4) 9 2) bb9_3208=true := by decide +kernel
def bb9_3211 : Cover := (.fork 3 3 (.four [10,3,3,3,3,3,3]) (.four [8,4,4,3,3,3,3]))
theorem cbb9_3211 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 9 2) 8 3) 9 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 14) 3 4) bb9_3211=true := by decide +kernel
def bb9_3214 : Cover := (.four [6,5,5,4,3,3,2])
theorem cbb9_3214 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 0 14) bb9_3214=true := by decide +kernel
def bb9_3220 : Cover := (.fork 0 20 (.four [17,4,4,3]) (.four [20,3,3,2]))
theorem cbb9_3220 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) 2 4) 7 2) 9 0) 8 0) bb9_3220=true := by decide +kernel
def bb9_3223 : Cover := (.fork 0 19 (.four [16,4,4,3,1]) (.four [19,3,3,2,1]))
theorem cbb9_3223 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) 8 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) 2 4) 7 2) 9 0) bb9_3223=true := by decide +kernel
def bb9_3227 : Cover := (.fork 0 18 (.four [15,4,4,3,1,1]) (.four [18,3,3,2,1,1]))
theorem cbb9_3227 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) 2 4) 7 2) 10 0) bb9_3227=true := by decide +kernel
def bb9_3230 : Cover := (.fork 0 17 (.four [15,4,4,2,1,1,1]) (.four [17,3,3,2,1,1,1]))
theorem cbb9_3230 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) 9 1) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) 2 4) 7 2) bb9_3230=true := by decide +kernel
def bb9_3233 : Cover := (.fork 4 3 (.four [16,3,3,3,1,1,1]) (.four [13,4,4,4,1,1,1]))
theorem cbb9_3233 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) 2 4) bb9_3233=true := by decide +kernel
def bb9_3236 : Cover := (.fork 1 5 (.fork 0 16 (.four [12,5,4,4,1,1,1]) (.four [14,4,4,3,1,1,1])) (.four [14,4,4,3,1,1,1]))
theorem cbb9_3236 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 6 3) 0 12) 0 15) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 13 0) 11 0) 8 1) bb9_3236=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
