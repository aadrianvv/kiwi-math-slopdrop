import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4924 : Cover := (.fork 7 2 (.four [11,6,4,2,1,1,1,1,1]) (.four [11,6,4,4,1,1,1]))
theorem cbb9_4924 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 4 4) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) 0 12) 0 11) bb9_4924=true := by decide +kernel
def bb9_4927 : Cover := (.fork 2 6 (.fork 7 2 (.four [12,5,4,2,1,1,1,1,1]) (.four [12,5,4,4,1,1,1])) (.four [12,5,4,3,1,1,1,1]))
theorem cbb9_4927 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 4 4) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) 0 12) bb9_4927=true := by decide +kernel
def bb9_4932 : Cover := (.four [13,4,4,3,1,1,1,1])
theorem cbb9_4932 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 4 4) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) bb9_4932=true := by decide +kernel
def bb9_4936 : Cover := (.fork 3 3 (.four [11,4,3,3,1,1,1,1,1,1,1]) (.four [11,5,3,3,1,1,1,1,1,1]))
theorem cbb9_4936 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 0 12) 0 11) 4 3) bb9_4936=true := by decide +kernel
def bb9_4939 : Cover := (.fork 2 6 (.fork 7 2 (.four [11,6,4,2,1,1,1,1,1]) (.four [11,6,4,4,1,1,1])) (.four [11,6,4,3,1,1,1,1]))
theorem cbb9_4939 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 8) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 0 12) 0 11) bb9_4939=true := by decide +kernel
def bb9_4944 : Cover := (.fork 4 3 (.fork 3 3 (.four [12,4,3,3,1,1,1,1,1,1]) (.four [12,5,3,3,1,1,1,1,1])) (.four [12,5,4,3,1,1,1,1]))
theorem cbb9_4944 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 8) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 0 12) bb9_4944=true := by decide +kernel
def bb9_4950 : Cover := (.fork 0 14 (.fork 4 3 (.four [13,4,3,3,1,1,1,1,1]) (.four [13,5,4,3,1,1,1])) (.four [15,4,3,3,1,1,1]))
theorem cbb9_4950 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 8) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 2 6) bb9_4950=true := by decide +kernel
def bb9_4955 : Cover := (.four [13,5,3,3,1,1,1,1])
theorem cbb9_4955 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 8) 0 13) 2 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) bb9_4955=true := by decide +kernel
def bb9_4961 : Cover := (.fork 4 3 (.four [11,7,2,2,1,1,1,1,1,1]) (.four [11,9,2,2,1,1,1,1]))
theorem cbb9_4961 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 6 2) 0 12) 0 11) 2 7) 2 6) bb9_4961=true := by decide +kernel
def bb9_4964 : Cover := (.fork 4 3 (.four [11,8,2,2,1,1,1,1,1]) (.four [11,9,3,2,1,1,1]))
theorem cbb9_4964 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 6 2) 0 12) 0 11) 2 7) bb9_4964=true := by decide +kernel
def bb9_4967 : Cover := (.four [11,9,2,2,1,1,1,1])
theorem cbb9_4967 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 2 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 6 2) 0 12) 0 11) bb9_4967=true := by decide +kernel
def bb9_4968 : Cover := (.fork 9 0 (.four [12,9,4,2,1]) (.four [12,7,2,2,1,1,1,1,1]))
theorem cbb9_4968 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 6 2) 0 12) bb9_4968=true := by decide +kernel
def bb9_4971 : Cover := (.four [13,7,2,2,1,1,1,1])
theorem cbb9_4971 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 0 13) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 6 2) bb9_4971=true := by decide +kernel
def bb9_4975 : Cover := (.fork 0 11 (.fork 7 2 (.four [11,6,4,2,1,1,1,1,1]) (.four [11,6,4,3,1,1,1,1])) (.four [12,5,4,3,1,1,1,1]))
theorem cbb9_4975 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 9) 2 6) 0 12) bb9_4975=true := by decide +kernel
def bb9_4980 : Cover := (.four [13,6,3,3,1,1,1])
theorem cbb9_4980 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 6 3) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 9) 2 6) bb9_4980=true := by decide +kernel
def bb9_4981 : Cover := (.four [11,6,4,3,1,1,1,1])
theorem cbb9_4981 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 6 3) 2 7) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 9) bb9_4981=true := by decide +kernel
def bb9_4982 : Cover := (.four [11,6,4,3,1,1,1,1])
theorem cbb9_4982 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 9) 6 3) 1 10) (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) bb9_4982=true := by decide +kernel
def bb9_4988 : Cover := (.fork 1 8 (.fork 1 7 (.four [11,7,2,2,1,1,1,1,1,1]) (.four [11,8,2,2,1,1,1,1,1])) (.four [11,9,2,2,1,1,1,1]))
theorem cbb9_4988 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 2 6) 3 5) 0 12) 0 11) bb9_4988=true := by decide +kernel
def bb9_4993 : Cover := (.fork 1 8 (.fork 1 7 (.four [12,7,2,2,1,1,1,1,1]) (.four [12,8,2,2,1,1,1,1])) (.four [12,9,2,2,1,1,1]))
theorem cbb9_4993 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 2 6) 3 5) 0 12) bb9_4993=true := by decide +kernel
def bb9_4998 : Cover := (.four [13,7,2,2,1,1,1,1])
theorem cbb9_4998 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 2 6) 3 5) bb9_4998=true := by decide +kernel
def bb9_5000 : Cover := (.fork 4 4 (.fork 0 12 (.four [11,7,3,2,1,1,1,1,1]) (.four [13,7,3,2,1,1,1])) (.four [11,7,5,2,1,1,1]))
theorem cbb9_5000 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 3 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 2 6) 1 7) bb9_5000=true := by decide +kernel
def bb9_5005 : Cover := (.four [11,8,3,2,1,1,1,1])
theorem cbb9_5005 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 3 6) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 2 6) bb9_5005=true := by decide +kernel
def bb9_5008 : Cover := (.fork 1 8 (.fork 4 4 (.four [11,7,3,2,1,1,1,1,1]) (.four [11,7,5,2,1,1,1])) (.four [11,9,3,2,1,1,1]))
theorem cbb9_5008 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 2 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 3 5) 0 11) bb9_5008=true := by decide +kernel
def bb9_5013 : Cover := (.four [12,7,3,2,1,1,1,1])
theorem cbb9_5013 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 2 7) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) 3 5) bb9_5013=true := by decide +kernel
def bb9_5014 : Cover := (.four [11,7,4,2,1,1,1,1])
theorem cbb9_5014 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 2 7) 3 6) (upperCut (upperCut (fun _=>tri 9) 8 1) 6 2) bb9_5014=true := by decide +kernel
def bb9_5018 : Cover := (.fork 3 5 (.fork 1 8 (.four [11,6,3,3,1,1,1,1,1]) (.four [11,8,3,3,1,1,1])) (.four [11,7,3,3,1,1,1,1]))
theorem cbb9_5018 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 6 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 0 11) 2 6) 5 3) bb9_5018=true := by decide +kernel
def bb9_5023 : Cover := (.four [11,6,4,4,1,1,1])
theorem cbb9_5023 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 6 3) 5 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 0 11) 2 6) bb9_5023=true := by decide +kernel
def bb9_5024 : Cover := (.four [11,6,4,3,1,1,1,1])
theorem cbb9_5024 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 6 3) 2 7) (upperCut (upperCut (fun _=>tri 9) 8 1) 0 11) bb9_5024=true := by decide +kernel
def bb9_5025 : Cover := (.four [12,5,4,3,1,1,1,1])
theorem cbb9_5025 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 3 5) 6 3) 0 12) (upperCut (fun _=>tri 9) 8 1) bb9_5025=true := by decide +kernel
def bb9_5034 : Cover := (.fork 2 6 (.four [11,5,2,2,2,1,1,1,1,1,1]) (.fork 3 5 (.four [11,5,2,2,2,1,1,1,1,1,1]) (.four [11,7,2,2,2,1,1,1,1])))
theorem cbb9_5034 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 0 11) 4 3) 15 0) bb9_5034=true := by decide +kernel
def bb9_5039 : Cover := (.fork 2 4 (.fork 4 2 (.four [7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,3,2,2,2,1,1,1,1,1,1,1,1,1,1])) (.four [9,3,2,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_5039 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 0 11) 4 3) bb9_5039=true := by decide +kernel
def bb9_5044 : Cover := (.fork 11 0 (.four [11,7,4,2,2,1,1]) (.four [11,4,2,2,2,1,1,1,1,1,1,1]))
theorem cbb9_5044 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 0 11) bb9_5044=true := by decide +kernel
def bb9_5050 : Cover := (.fork 2 4 (.four [8,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,2,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_5050 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 3 4) 3 3) 4 2) bb9_5050=true := by decide +kernel
def bb9_5053 : Cover := (.fork 5 2 (.four [11,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [11,3,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_5053 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 3 4) 3 3) bb9_5053=true := by decide +kernel
def bb9_5057 : Cover := (.fork 2 4 (.four [10,4,2,2,2,1,1,1,1,1,1,1,1]) (.four [11,4,2,2,2,1,1,1,1,1,1,1]))
theorem cbb9_5057 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 3 4) 2 5) bb9_5057=true := by decide +kernel
def bb9_5060 : Cover := (.fork 2 6 (.four [12,4,2,2,2,1,1,1,1,1,1]) (.four [12,5,2,2,2,1,1,1,1,1]))
theorem cbb9_5060 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 8 2) 0 12) 3 4) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 12) 9 1) 1 8) 1 7) 6 2) 3 4) bb9_5060=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
