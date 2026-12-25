import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0726 : Cover := (.fork 2 5 (.four [5,3,3,2,2,2,2,1,1]) (.fork 4 2 (.four [5,3,3,2,2,2,2,1,1]) (.four [7,3,3,2,2,1,1,1,1])))
theorem cbb8_0726 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 1 6) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) bb8_0726=true := by decide +kernel
def bb8_0733 : Cover := (.fork 2 5 (.four [7,3,3,3,1,1,1,1,1]) (.four [8,4,2,2,1,1,1,1,1]))
theorem cbb8_0733 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 7) 8 1) bb8_0733=true := by decide +kernel
def bb8_0736 : Cover := (.fork 9 1 (.four [7,3,3,2,2,1,1,1,1]) (.four [5,3,2,2,2,2,2,2,1]))
theorem cbb8_0736 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 1 7) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 7) bb8_0736=true := by decide +kernel
def bb8_0739 : Cover := (.fork 7 1 (.four [8,4,3,1,1,1,1,1,1]) (.fork 11 0 (.four [5,3,3,2,2,2,2,2]) (.four [5,3,2,2,2,2,2,2,1])))
theorem cbb8_0739 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 1 7) 1 8) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) bb8_0739=true := by decide +kernel
def bb8_0748 : Cover := (.four [7,4,4,3,1,1,1])
theorem cbb8_0748 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) 1 6) 1 5) 8 1) bb8_0748=true := by decide +kernel
def bb8_0750 : Cover := (.four [5,3,3,3,2,2,2,1])
theorem cbb8_0750 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) 1 6) 1 5) 5 2) bb8_0750=true := by decide +kernel
def bb8_0751 : Cover := (.fork 1 4 (.fork 4 3 (.four [5,3,3,3,2,2,2,1]) (.four [7,4,3,2,2,2,1])) (.four [8,3,3,2,2,2,1]))
theorem cbb8_0751 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 8 2) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) 1 6) 1 5) bb8_0751=true := by decide +kernel
def bb8_0756 : Cover := (.fork 4 3 (.fork 2 5 (.four [5,3,3,3,2,2,2,1]) (.four [8,5,2,2,2,1,1])) (.four [8,4,3,2,2,1,1]))
theorem cbb8_0756 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) 1 6) bb8_0756=true := by decide +kernel
def bb8_0762 : Cover := (.fork 1 7 (.fork 2 4 (.four [7,4,3,2,2,2,1]) (.four [8,5,2,2,2,1,1])) (.four [8,5,2,2,2,1,1]))
theorem cbb8_0762 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) 2 5) bb8_0762=true := by decide +kernel
def bb8_0767 : Cover := (.four [8,6,2,2,1,1,1])
theorem cbb8_0767 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 1 7) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) bb8_0767=true := by decide +kernel
def bb8_0769 : Cover := (.four [8,5,2,1,1,1,1,1,1])
theorem cbb8_0769 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 11 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 6 1) bb8_0769=true := by decide +kernel
def bb8_0771 : Cover := (.fork 5 2 (.fork 2 4 (.four [5,3,2,2,2,2,2,2,1]) (.four [8,2,2,2,2,2,1,1,1])) (.four [4,4,3,3,2,2,1,1,1]))
theorem cbb8_0771 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 11 1) 6 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 1 5) bb8_0771=true := by decide +kernel
def bb8_0776 : Cover := (.four [6,3,3,2,2,2,1,1,1])
theorem cbb8_0776 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 11 1) 6 2) 1 6) (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) bb8_0776=true := by decide +kernel
def bb8_0781 : Cover := (.fork 3 3 (.four [3,3,3,3,2,1,1,1,1,1,1,1]) (.fork 5 2 (.four [6,2,2,2,2,1,1,1,1,1,1,1]) (.four [4,4,3,2,1,1,1,1,1,1,1,1])))
theorem cbb8_0781 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 9 1) bb8_0781=true := by decide +kernel
def bb8_0788 : Cover := (.four [4,2,2,2,2,2,2,1,1,1,1,1])
theorem cbb8_0788 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 11 1) 4 2) bb8_0788=true := by decide +kernel
def bb8_0789 : Cover := (.fork 1 3 (.fork 5 2 (.four [4,2,2,2,2,2,2,1,1,1,1,1]) (.four [3,3,3,2,2,2,2,1,1,1,1])) (.four [4,3,2,2,2,2,2,1,1,1,1]))
theorem cbb8_0789 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 11 1) bb8_0789=true := by decide +kernel
def bb8_0797 : Cover := (.fork 14 1 (.one [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1]) (.one [2,2,2,2,2,2,2,2,2,2,2,2,2,2]))
theorem cbb8_0797 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 1 3) 2 2) 1 2) bb8_0797=true := by decide +kernel
def bb8_0800 : Cover := (.fork 13 1 (.four [2,2,2,2,2,2,2,2,2,1,1,1]) (.one [3,2,2,2,2,2,2,2,2,2,2,2,2,1]))
theorem cbb8_0800 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 1 3) 2 2) bb8_0800=true := by decide +kernel
def bb8_0804 : Cover := (.fork 12 1 (.four [3,2,2,2,2,2,2,2,1,1,1,1]) (.fork 13 1 (.four [3,2,2,2,2,2,2,2,2,1,1]) (.four [3,2,2,2,2,2,2,2,2,2])))
theorem cbb8_0804 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 1 3) 3 2) bb8_0804=true := by decide +kernel
def bb8_0809 : Cover := (.four [3,2,2,2,2,2,2,2,2,1,1])
theorem cbb8_0809 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) 2 3) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 1 3) bb8_0809=true := by decide +kernel
def bb8_0811 : Cover := (.fork 12 1 (.four [3,2,2,2,2,2,2,2,1,1,1,1]) (.fork 13 1 (.four [3,2,2,2,2,2,2,2,2,1,1]) (.four [3,2,2,2,2,2,2,2,2,2])))
theorem cbb8_0811 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 2 2) bb8_0811=true := by decide +kernel
def bb8_0816 : Cover := (.four [3,2,2,2,2,2,2,2,2,1,1])
theorem cbb8_0816 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) 1 4) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) bb8_0816=true := by decide +kernel
def bb8_0818 : Cover := (.four [6,3,3,1,1,1,1,1,1,1,1,1])
theorem cbb8_0818 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 7 1) bb8_0818=true := by decide +kernel
def bb8_0820 : Cover := (.fork 4 2 (.fork 3 2 (.four [4,2,2,2,2,2,2,2,2,1]) (.four [5,3,2,2,2,2,2,1,1,1])) (.four [5,3,3,2,2,2,1,1,1,1]))
theorem cbb8_0820 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 5) 7 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 14 0) bb8_0820=true := by decide +kernel
def bb8_0825 : Cover := (.fork 2 3 (.fork 3 2 (.four [3,2,2,2,2,2,2,2,1,1,1,1]) (.four [4,3,2,2,2,2,1,1,1,1,1,1])) (.four [5,2,2,2,2,2,1,1,1,1,1,1]))
theorem cbb8_0825 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 5) 7 2) 14 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) bb8_0825=true := by decide +kernel
def bb8_0835 : Cover := (.fork 11 1 (.one [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]) (.fork 12 1 (.one [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]) (.one [2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1])))
theorem cbb8_0835 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 3 2) 1 3) 1 2) bb8_0835=true := by decide +kernel
def bb8_0841 : Cover := (.fork 10 1 (.four [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.fork 11 1 (.four [2,2,2,2,2,2,2,1,1,1,1,1,1,1]) (.four [2,2,2,2,2,2,2,2,1,1,1,1,1])))
theorem cbb8_0841 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 3 2) 1 3) 2 2) bb8_0841=true := by decide +kernel
def bb8_0846 : Cover := (.fork 9 1 (.four [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,2,2,2,2,2,1,1,1,1,1,1,1]))
theorem cbb8_0846 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 1 3) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 3 2) 1 3) bb8_0846=true := by decide +kernel
def bb8_0850 : Cover := (.fork 2 2 (.fork 9 1 (.four [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,2,2,2,2,2,1,1,1,1,1,1,1])) (.four [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0850 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 3 2) 1 4) bb8_0850=true := by decide +kernel
def bb8_0855 : Cover := (.four [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb8_0855 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 1 4) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 3 2) bb8_0855=true := by decide +kernel
def bb8_0858 : Cover := (.fork 4 2 (.four [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0858 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 1 3) 5 2) bb8_0858=true := by decide +kernel
def bb8_0861 : Cover := (.fork 17 0 (.four [4,3,3,2,1,1,1,1,1,1,1,1,1]) (.four [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0861 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 3 3) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 1 3) bb8_0861=true := by decide +kernel
def bb8_0864 : Cover := (.fork 1 4 (.fork 4 2 (.four [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1])) (.four [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0864 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 3 3) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) bb8_0864=true := by decide +kernel
def bb8_0869 : Cover := (.fork 17 0 (.fork 1 4 (.four [4,3,2,2,2,1,1,1,1,1,1,1,1]) (.four [6,2,2,2,1,1,1,1,1,1,1,1,1])) (.four [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0869 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) bb8_0869=true := by decide +kernel
def bb8_0876 : Cover := (.four [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0876 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 21 0) 5 1) bb8_0876=true := by decide +kernel
def bb8_0880 : Cover := (.fork 9 1 (.one [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0880 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 21 0) 1 3) 2 2) 1 2) bb8_0880=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
