import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0883 : Cover := (.fork 8 1 (.four [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0883 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 5 2) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 21 0) 1 3) 2 2) bb8_0883=true := by decide +kernel
def bb8_0886 : Cover := (.fork 3 2 (.four [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0886 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 5 2) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 21 0) 1 3) bb8_0886=true := by decide +kernel
def bb8_0889 : Cover := (.four [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0889 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 5 2) 1 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 21 0) bb8_0889=true := by decide +kernel
def bb8_0894 : Cover := (.fork 1 1 .critical (.one [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0894 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 4 1) 1 2) 2 1) bb8_0894=true := by decide +kernel
def bb8_0897 : Cover := (.fork 3 1 (.one [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0897 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 2 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 4 1) 1 2) bb8_0897=true := by decide +kernel
def bb8_0901 : Cover := (.fork 2 1 (.one [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 3 1 (.one [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb8_0901 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 4 1) 2 2) bb8_0901=true := by decide +kernel
def bb8_0906 : Cover := (.fork 3 1 (.one [3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0906 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 1 3) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 4 1) bb8_0906=true := by decide +kernel
def bb8_0911 : Cover := (.fork 5 1 (.one [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0911 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 1 2) 6 1) bb8_0911=true := by decide +kernel
def bb8_0914 : Cover := (.fork 7 1 (.one [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0914 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 4 2) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 1 2) bb8_0914=true := by decide +kernel
def bb8_0918 : Cover := (.fork 5 1 (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 6 1 (.four [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb8_0918 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 4 2) 1 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 2 2) bb8_0918=true := by decide +kernel
def bb8_0923 : Cover := (.four [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0923 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 4 2) 1 3) 2 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) bb8_0923=true := by decide +kernel
def bb8_0927 : Cover := (.fork 2 1 (.one [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0927 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 2 2) 1 4) 3 1) bb8_0927=true := by decide +kernel
def bb8_0930 : Cover := (.fork 4 1 (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0930 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 1 4) 3 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 2 2) 1 4) bb8_0930=true := by decide +kernel
def bb8_0933 : Cover := (.fork 3 1 (.fork 2 1 (.one [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0933 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 1 4) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 2 2) bb8_0933=true := by decide +kernel
def bb8_0938 : Cover := (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0938 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 1 4) 2 3) (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) bb8_0938=true := by decide +kernel
def bb8_0941 : Cover := (.fork 7 1 (.four [7,3,3,1,1,1,1,1,1,1,1]) (.four [3,3,2,2,2,2,2,2,1,1,1]))
theorem cbb8_0941 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 15 0) 2 4) bb8_0941=true := by decide +kernel
def bb8_0945 : Cover := (.fork 3 3 (.four [6,3,2,2,2,1,1,1,1,1,1]) (.four [8,3,2,1,1,1,1,1,1,1,1]))
theorem cbb8_0945 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 15 0) 2 5) bb8_0945=true := by decide +kernel
def bb8_0948 : Cover := (.fork 14 0 (.four [8,3,2,2,1,1,1,1,1,1]) (.four [8,3,2,1,1,1,1,1,1,1,1]))
theorem cbb8_0948 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 2 5) 2 6) (upperCut (upperCut (fun _=>tri 8) 0 8) 15 0) bb8_0948=true := by decide +kernel
def bb8_0954 : Cover := (.fork 3 1 (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0954 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 2 3) 5 1) 2 2) bb8_0954=true := by decide +kernel
def bb8_0957 : Cover := (.fork 3 2 (.four [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0957 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) 2 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 2 3) 5 1) bb8_0957=true := by decide +kernel
def bb8_0962 : Cover := (.fork 2 2 (.fork 7 1 (.four [4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,2,2,2,2,2,1,1,1,1,1,1,1,1])) (.four [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0962 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 2 3) 1 6) 3 2) bb8_0962=true := by decide +kernel
def bb8_0967 : Cover := (.four [4,3,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0967 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) 5 2) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 2 3) 1 6) bb8_0967=true := by decide +kernel
def bb8_0968 : Cover := (.four [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0968 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) 5 2) 1 7) (upperCut (upperCut (fun _=>tri 8) 0 8) 2 3) bb8_0968=true := by decide +kernel
def bb8_0969 : Cover := (.fork 4 1 (.fork 17 0 (.four [8,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0969 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 6) 15 1) 2 4) (upperCut (fun _=>tri 8) 0 8) bb8_0969=true := by decide +kernel
def bb8_0981 : Cover := (.fork 0 14 (.four [5,2,2,2,2,2,2,2,2]) (.four [5,2,2,2,2,2,2,1,1,1,1]))
theorem cbb8_0981 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) 0 16) 2 2) 12 0) bb8_0981=true := by decide +kernel
def bb8_0984 : Cover := (.fork 0 13 (.four [5,2,2,2,2,2,2,2,2]) (.fork 1 3 (.four [5,2,2,2,2,2,2,2,1,1]) (.four [9,2,2,2,2,1,1,1,1])))
theorem cbb8_0984 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) 0 16) 2 2) bb8_0984=true := by decide +kernel
def bb8_0990 : Cover := (.fork 12 0 (.four [5,3,3,2,2,2,2,2]) (.fork 0 11 (.four [5,2,2,2,2,2,2,2,2]) (.four [5,3,3,2,2,2,2,1,1])))
theorem cbb8_0990 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) 0 16) 0 13) bb8_0990=true := by decide +kernel
def bb8_0995 : Cover := (.fork 7 1 (.four [11,2,2,1,1,1,1,1,1]) (.four [5,3,3,2,2,2,2,1,1]))
theorem cbb8_0995 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 2 3) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) 0 16) bb8_0995=true := by decide +kernel
def bb8_0999 : Cover := (.four [13,1,1,1,1,1,1,1,1])
theorem cbb8_0999 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 0 17) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) 4 1) bb8_0999=true := by decide +kernel
def bb8_1001 : Cover := (.fork 0 18 (.fork 0 17 (.four [10,2,2,2,2,2,1]) (.four [11,2,2,2,2,1,1])) (.four [12,2,2,2,1,1,1]))
theorem cbb8_1001 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 0 17) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) 11 0) bb8_1001=true := by decide +kernel
def bb8_1006 : Cover := (.four [9,2,2,2,2,1,1,1,1])
theorem cbb8_1006 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 0 17) 4 2) 11 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 3 2) bb8_1006=true := by decide +kernel
def bb8_1008 : Cover := (.four [7,3,3,3,1,1,1,1,1])
theorem cbb8_1008 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 8 1) bb8_1008=true := by decide +kernel
def bb8_1012 : Cover := (.four [4,3,2,2,2,2,2,2,2])
theorem cbb8_1012 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 0 10) 0 9) 6 2) bb8_1012=true := by decide +kernel
def bb8_1014 : Cover := (.fork 7 2 (.four [5,3,3,2,2,2,2,1,1]) (.fork 8 2 (.four [4,3,3,3,2,2,2,1,1]) (.four [5,3,3,3,3,2,1,1])))
theorem cbb8_1014 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 0 10) 0 9) 1 3) bb8_1014=true := by decide +kernel
def bb8_1019 : Cover := (.fork 7 2 (.four [5,3,3,2,2,2,2,1,1]) (.four [5,3,3,3,3,2,1,1]))
theorem cbb8_1019 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) 6 3) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 0 10) 0 9) bb8_1019=true := by decide +kernel
def bb8_1023 : Cover := (.four [5,3,2,2,2,2,2,2,1])
theorem cbb8_1023 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 9) 3 3) 8 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 2 3) 13 0) 1 5) 0 10) 5 2) bb8_1023=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
