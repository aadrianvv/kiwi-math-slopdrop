import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_5064 : Cover := (.fork 3 5 (.fork 4 3 (.four [12,4,2,2,2,1,1,1,1,1,1]) (.four [12,6,2,2,2,1,1,1,1])) (.four [12,6,2,2,2,1,1,1,1]))
theorem cbb9_5064 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 5 2) bb9_5064=true := by decide +kernel
def bb9_5069 : Cover := (.four [12,6,2,2,2,1,1,1,1])
theorem cbb9_5069 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) 3 5) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) bb9_5069=true := by decide +kernel
def bb9_5071 : Cover := (.fork 5 3 (.four [11,7,3,3,3,1]) (.four [11,5,4,4,3,1]))
theorem cbb9_5071 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 10 0) bb9_5071=true := by decide +kernel
def bb9_5076 : Cover := (.fork 2 5 (.fork 0 11 (.four [10,3,3,2,2,1,1,1,1,1,1,1,1]) (.four [11,3,3,2,2,1,1,1,1,1,1,1])) (.four [11,5,3,2,2,1,1,1,1,1]))
theorem cbb9_5076 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 6 3) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 7 2) 4 3) bb9_5076=true := by decide +kernel
def bb9_5081 : Cover := (.four [11,4,4,2,2,1,1,1,1,1])
theorem cbb9_5081 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 6 3) 10 1) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 7 2) bb9_5081=true := by decide +kernel
def bb9_5083 : Cover := (.fork 0 11 (.fork 4 3 (.four [9,3,3,3,3,1,1,1,1,1,1,1]) (.four [10,4,4,3,3,1,1,1,1])) (.four [9,4,3,3,3,1,1,1,1,1,1]))
theorem cbb9_5083 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 6 3) 10 1) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 2 4) bb9_5083=true := by decide +kernel
def bb9_5088 : Cover := (.four [10,4,3,3,3,1,1,1,1,1])
theorem cbb9_5088 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 6 3) 10 1) 7 3) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) bb9_5088=true := by decide +kernel
def bb9_5093 : Cover := (.fork 7 2 (.four [11,8,4,2,2,1]) (.four [11,7,3,3,3,1]))
theorem cbb9_5093 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 4 3) 12 0) 10 0) bb9_5093=true := by decide +kernel
def bb9_5096 : Cover := (.fork 6 2 (.four [11,8,2,2,2,1,1,1]) (.four [11,5,3,3,3,1,1,1]))
theorem cbb9_5096 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 4 3) 12 0) bb9_5096=true := by decide +kernel
def bb9_5100 : Cover := (.fork 5 2 (.four [11,6,2,2,2,1,1,1,1,1]) (.four [11,3,3,3,3,1,1,1,1,1]))
theorem cbb9_5100 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 4 3) 14 0) bb9_5100=true := by decide +kernel
def bb9_5104 : Cover := (.fork 2 3 (.fork 4 2 (.four [8,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,3,3,3,2,1,1,1,1,1,1,1,1,1])) (.four [8,3,3,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_5104 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 12 1) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 4 3) 2 4) bb9_5104=true := by decide +kernel
def bb9_5109 : Cover := (.four [10,3,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb9_5109 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 12 1) 14 1) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 4 3) bb9_5109=true := by decide +kernel
def bb9_5112 : Cover := (.fork 2 5 (.fork 2 4 (.four [10,3,3,3,3,1,1,1,1,1,1]) (.four [11,3,3,3,3,1,1,1,1,1])) (.four [11,4,3,3,3,1,1,1,1]))
theorem cbb9_5112 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 3 4) 5 3) bb9_5112=true := by decide +kernel
def bb9_5117 : Cover := (.four [9,4,4,4,3,1,1,1,1])
theorem cbb9_5117 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) 3 4) bb9_5117=true := by decide +kernel
def bb9_5118 : Cover := (.four [9,5,4,3,3,1,1,1,1])
theorem cbb9_5118 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 4 4) 3 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 0 11) bb9_5118=true := by decide +kernel
def bb9_5122 : Cover := (.fork 3 3 (.fork 2 3 (.four [8,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,3,2,2,2,1,1,1,1,1,1,1,1,1])) (.four [11,4,2,2,2,1,1,1,1,1,1,1]))
theorem cbb9_5122 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 2 5) 6 2) 2 4) bb9_5122=true := by decide +kernel
def bb9_5128 : Cover := (.fork 3 3 (.four [11,3,2,2,2,1,1,1,1,1,1,1,1]) (.four [12,4,2,2,2,1,1,1,1,1,1]))
theorem cbb9_5128 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 0 12) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 2 5) 6 2) 3 4) bb9_5128=true := by decide +kernel
def bb9_5131 : Cover := (.fork 5 2 (.four [12,5,2,2,2,1,1,1,1,1]) (.four [12,7,2,2,2,1,1,1]))
theorem cbb9_5131 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 0 12) 2 5) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 2 5) 6 2) bb9_5131=true := by decide +kernel
def bb9_5134 : Cover := (.fork 4 3 (.fork 2 4 (.four [10,3,3,3,3,1,1,1,1,1,1]) (.four [12,3,3,3,3,1,1,1,1])) (.four [11,4,4,3,3,1,1,1]))
theorem cbb9_5134 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 0 12) 6 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 2 5) bb9_5134=true := by decide +kernel
def bb9_5139 : Cover := (.fork 5 2 (.fork 11 0 (.four [12,8,2,2,2,1,1]) (.four [12,3,2,2,2,1,1,1,1,1,1,1])) (.four [11,4,3,3,3,1,1,1,1]))
theorem cbb9_5139 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 8) 0 12) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) bb9_5139=true := by decide +kernel
def bb9_5150 : Cover := (.fork 3 2 (.four [9,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,2,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_5150 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) 2 4) 3 3) 2 3) 5 2) bb9_5150=true := by decide +kernel
def bb9_5153 : Cover := (.fork 7 2 (.four [11,3,3,2,2,1,1,1,1,1,1,1]) (.four [11,3,3,3,3,1,1,1,1,1]))
theorem cbb9_5153 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) 2 4) 3 3) 2 3) bb9_5153=true := by decide +kernel
def bb9_5156 : Cover := (.fork 5 2 (.four [11,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.fork 7 2 (.four [11,4,3,2,2,1,1,1,1,1,1]) (.four [11,4,3,3,3,1,1,1,1])))
theorem cbb9_5156 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) 2 4) 3 3) bb9_5156=true := by decide +kernel
def bb9_5161 : Cover := (.fork 11 0 (.four [11,5,4,3,3,1,1]) (.four [9,4,3,3,2,1,1,1,1,1,1,1]))
theorem cbb9_5161 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) 2 4) bb9_5161=true := by decide +kernel
def bb9_5165 : Cover := (.four [11,6,4,3,3,1])
theorem cbb9_5165 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) 10 0) bb9_5165=true := by decide +kernel
def bb9_5167 : Cover := (.fork 12 0 (.four [11,5,3,3,3,1,1,1]) (.four [10,3,3,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_5167 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 5) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) 1 9) bb9_5167=true := by decide +kernel
def bb9_5171 : Cover := (.fork 5 2 (.fork 4 2 (.four [11,4,2,2,2,1,1,1,1,1,1,1]) (.four [11,6,2,2,2,1,1,1,1,1])) (.four [11,5,3,3,2,1,1,1,1]))
theorem cbb9_5171 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 5) 10 1) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) 1 10) bb9_5171=true := by decide +kernel
def bb9_5176 : Cover := (.four [11,4,3,2,2,1,1,1,1,1,1])
theorem cbb9_5176 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 2 5) 10 1) 1 10) 1 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 0 11) bb9_5176=true := by decide +kernel
def bb9_5181 : Cover := (.fork 2 3 (.four [10,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [12,2,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_5181 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) 1 10) 1 9) 5 2) bb9_5181=true := by decide +kernel
def bb9_5184 : Cover := (.fork 7 2 (.four [12,3,3,2,2,1,1,1,1,1,1]) (.four [12,3,3,3,3,1,1,1,1]))
theorem cbb9_5184 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) 1 10) 1 9) bb9_5184=true := by decide +kernel
def bb9_5188 : Cover := (.fork 2 3 (.four [11,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [12,3,2,2,2,1,1,1,1,1,1,1]))
theorem cbb9_5188 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) 1 10) 5 2) bb9_5188=true := by decide +kernel
def bb9_5191 : Cover := (.fork 7 2 (.four [12,4,3,2,2,1,1,1,1,1]) (.four [12,4,3,3,3,1,1,1]))
theorem cbb9_5191 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 1 10) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) 1 10) bb9_5191=true := by decide +kernel
def bb9_5196 : Cover := (.fork 2 3 (.four [12,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [12,4,2,2,2,1,1,1,1,1,1]))
theorem cbb9_5196 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) 5 2) 1 11) bb9_5196=true := by decide +kernel
def bb9_5199 : Cover := (.fork 2 3 (.four [12,3,2,2,2,1,1,1,1,1,1,1]) (.four [12,5,2,2,2,1,1,1,1,1]))
theorem cbb9_5199 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 1 11) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) 5 2) bb9_5199=true := by decide +kernel
def bb9_5202 : Cover := (.four [12,3,3,3,3,1,1,1,1])
theorem cbb9_5202 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 1 11) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 3 3) bb9_5202=true := by decide +kernel
def bb9_5204 : Cover := (.fork 5 2 (.fork 1 10 (.four [12,4,2,2,2,1,1,1,1,1,1]) (.four [12,6,2,2,2,1,1,1,1])) (.four [12,3,3,3,3,1,1,1,1]))
theorem cbb9_5204 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 1 9) 0 12) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 2 5) 4 3) bb9_5204=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
