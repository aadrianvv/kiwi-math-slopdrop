import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1997 : Cover := (.fork 0 13 (.fork 1 11 (.four [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,4,1,1,1,1,1,1,1,1,1,1,1])) (.four [14,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1997 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 2 4) 4 2) bb9_1997=true := by decide +kernel
def bb9_2002 : Cover := (.four [13,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2002 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) 4 2) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 2 4) bb9_2002=true := by decide +kernel
def bb9_2003 : Cover := (.four [13,4,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2003 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) 4 2) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) bb9_2003=true := by decide +kernel
def bb9_2008 : Cover := (.fork 0 18 (.fork 0 16 (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2008 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) 1 11) 2 2) 1 10) bb9_2008=true := by decide +kernel
def bb9_2013 : Cover := (.fork 0 17 (.fork 3 1 (.four [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2013 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) 1 11) 2 2) bb9_2013=true := by decide +kernel
def bb9_2020 : Cover := (.fork 1 10 (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2020 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) 1 11) 0 16) 0 15) bb9_2020=true := by decide +kernel
def bb9_2023 : Cover := (.fork 1 10 (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2023 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 2 3) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) 1 11) 0 16) bb9_2023=true := by decide +kernel
def bb9_2026 : Cover := (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2026 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 2 3) 0 17) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) 1 11) bb9_2026=true := by decide +kernel
def bb9_2027 : Cover := (.fork 3 1 (.fork 15 0 (.four [15,4,1,1,1,1,1,1,1,1,1]) (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2027 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 1 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) bb9_2027=true := by decide +kernel
def bb9_2034 : Cover := (.fork 3 2 (.fork 2 5 (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [15,2,1,1,1,1,1,1,1,1,1,1,1])) (.four [15,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2034 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 15) 1 10) bb9_2034=true := by decide +kernel
def bb9_2039 : Cover := (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2039 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 2 4) 1 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 15) bb9_2039=true := by decide +kernel
def bb9_2040 : Cover := (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2040 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 2 4) 0 16) (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) bb9_2040=true := by decide +kernel
def bb9_2048 : Cover := (.four [9,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2048 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) 0 11) 21 0) 1 9) bb9_2048=true := by decide +kernel
def bb9_2049 : Cover := (.fork 2 3 (.four [10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 4 2 (.four [10,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,5,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_2049 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) 0 11) 21 0) bb9_2049=true := by decide +kernel
def bb9_2054 : Cover := (.fork 0 9 (.fork 23 0 (.four [8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2054 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 21 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) 0 11) bb9_2054=true := by decide +kernel
def bb9_2060 : Cover := (.fork 18 0 (.four [12,4,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2060 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) 0 12) bb9_2060=true := by decide +kernel
def bb9_2065 : Cover := (.fork 3 2 (.four [10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2065 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) 1 10) 2 3) bb9_2065=true := by decide +kernel
def bb9_2068 : Cover := (.fork 4 2 (.four [12,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,3,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2068 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 12) 0 13) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) 1 10) bb9_2068=true := by decide +kernel
def bb9_2071 : Cover := (.fork 15 0 (.four [13,6,1,1,1,1,1,1,1,1,1]) (.four [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2071 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 12) 0 13) 1 11) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) bb9_2071=true := by decide +kernel
def bb9_2076 : Cover := (.fork 0 16 (.fork 1 8 (.four [11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [12,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [14,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2076 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 3 2) 1 9) bb9_2076=true := by decide +kernel
def bb9_2082 : Cover := (.fork 0 15 (.fork 0 14 (.four [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [14,2,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [15,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2082 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 3 2) 2 2) bb9_2082=true := by decide +kernel
def bb9_2087 : Cover := (.four [14,2,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2087 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) 1 10) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 3 2) bb9_2087=true := by decide +kernel
def bb9_2090 : Cover := (.fork 0 14 (.fork 1 10 (.four [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [14,4,1,1,1,1,1,1,1,1,1,1])) (.four [14,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2090 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 4 2) 0 15) bb9_2090=true := by decide +kernel
def bb9_2095 : Cover := (.four [15,2,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2095 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) 3 3) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 4 2) bb9_2095=true := by decide +kernel
def bb9_2096 : Cover := (.four [13,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2096 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) 3 3) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) bb9_2096=true := by decide +kernel
def bb9_2101 : Cover := (.four [10,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2101 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 0 12) 4 2) 20 0) 2 3) bb9_2101=true := by decide +kernel
def bb9_2102 : Cover := (.fork 0 11 (.four [10,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 3 2 (.four [11,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [12,2,2,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_2102 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 0 12) 4 2) 20 0) bb9_2102=true := by decide +kernel
def bb9_2107 : Cover := (.fork 0 9 (.fork 23 0 (.four [8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2107 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 20 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 0 12) 4 2) bb9_2107=true := by decide +kernel
def bb9_2113 : Cover := (.fork 18 0 (.four [10,4,3,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2113 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 0 12) 2 3) bb9_2113=true := by decide +kernel
def bb9_2116 : Cover := (.fork 17 0 (.four [10,5,3,1,1,1,1,1,1,1,1,1,1]) (.four [7,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2116 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 4 3) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 0 12) bb9_2116=true := by decide +kernel
def bb9_2121 : Cover := (.fork 0 15 (.fork 1 8 (.four [10,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [13,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2121 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 3 2) 1 9) bb9_2121=true := by decide +kernel
def bb9_2127 : Cover := (.fork 0 13 (.fork 1 11 (.four [12,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,3,2,1,1,1,1,1,1,1,1,1,1])) (.four [13,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2127 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 3 2) 0 14) bb9_2127=true := by decide +kernel
def bb9_2132 : Cover := (.four [14,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2132 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) 1 10) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 3 2) bb9_2132=true := by decide +kernel
def bb9_2135 : Cover := (.fork 0 13 (.fork 1 10 (.four [12,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,4,2,1,1,1,1,1,1,1,1,1])) (.four [13,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_2135 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 4 2) 0 14) bb9_2135=true := by decide +kernel
def bb9_2140 : Cover := (.four [14,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2140 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) 3 3) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 4 2) bb9_2140=true := by decide +kernel
def bb9_2141 : Cover := (.four [11,3,3,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_2141 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) 3 3) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) bb9_2141=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
