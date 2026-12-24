import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_2713 : Cover := (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1])
theorem cbb9_2713 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 0 9) 2 3) 2 2) bb9_2713=true := by decide +kernel
def bb9_2715 : Cover := (.fork 1 3 (.fork 17 1 (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1]) (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,2])) (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1]))
theorem cbb9_2715 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 0 9) 2 3) 1 4) bb9_2715=true := by decide +kernel
def bb9_2720 : Cover := (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1])
theorem cbb9_2720 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) 2 3) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 0 9) 2 3) bb9_2720=true := by decide +kernel
def bb9_2721 : Cover := (.fork 1 5 (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1]) (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_2721 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 0 9) bb9_2721=true := by decide +kernel
def bb9_2725 : Cover := (.four [5,2,2,2,2,2,2,2,2,2,1,1,1,1,1])
theorem cbb9_2725 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 14 1) bb9_2725=true := by decide +kernel
def bb9_2727 : Cover := (.fork 1 4 (.fork 1 3 (.one [3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]) (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1])) (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1]))
theorem cbb9_2727 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) 0 10) 14 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) 2 2) bb9_2727=true := by decide +kernel
def bb9_2732 : Cover := (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1])
theorem cbb9_2732 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 9) 0 10) 14 2) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 0 10) bb9_2732=true := by decide +kernel
def bb9_2737 : Cover := (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1])
theorem cbb9_2737 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) 0 13) 1 4) 15 1) bb9_2737=true := by decide +kernel
def bb9_2739 : Cover := (.four [3,2,2,2,2,2,2,2,2,2,2,2,1,1,1])
theorem cbb9_2739 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) 15 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) 0 13) 1 4) 16 1) bb9_2739=true := by decide +kernel
def bb9_2740 : Cover := (.fork 0 11 (.fork 1 2 (.one [3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]) (.four [3,2,2,2,2,2,2,2,2,2,2,2,2,1])) (.four [3,2,2,2,2,2,2,2,2,2,2,2,2,1]))
theorem cbb9_2740 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) 15 2) 16 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) 0 13) 1 4) bb9_2740=true := by decide +kernel
def bb9_2745 : Cover := (.fork 1 5 (.four [3,2,2,2,2,2,2,2,2,2,2,2,1,1,1]) (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_2745 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) 0 13) bb9_2745=true := by decide +kernel
def bb9_2749 : Cover := (.fork 0 15 (.fork 0 14 (.four [5,2,2,2,2,2,2,2,2,2,2,2,1]) (.four [6,2,2,2,2,2,2,2,2,2,2,1,1])) (.four [7,2,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_2749 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) 17 0) bb9_2749=true := by decide +kernel
def bb9_2754 : Cover := (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1])
theorem cbb9_2754 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) 0 14) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 2 2) bb9_2754=true := by decide +kernel
def bb9_2756 : Cover := (.fork 0 12 (.fork 0 11 (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1]) (.four [3,2,2,2,2,2,2,2,2,2,2,2,1,1,1])) (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1]))
theorem cbb9_2756 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) 1 4) bb9_2756=true := by decide +kernel
def bb9_2761 : Cover := (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1])
theorem cbb9_2761 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 0 11) 2 3) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 3 2) bb9_2761=true := by decide +kernel
def bb9_2763 : Cover := (.four [6,2,2,2,2,2,2,2,2,1,1,1,1,1,1])
theorem cbb9_2763 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 13 1) bb9_2763=true := by decide +kernel
def bb9_2765 : Cover := (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1])
theorem cbb9_2765 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) 13 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 15 1) bb9_2765=true := by decide +kernel
def bb9_2767 : Cover := (.kernel 2 [4,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,1] [6,6,5,5,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2])
theorem cbb9_2767 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) 13 2) 15 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 0 6) bb9_2767=true := by decide +kernel
def bb9_2769 : Cover := (.four [4,2,2,2,2,2,2,2,2,2,2,2,2])
theorem cbb9_2769 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) 13 2) 15 2) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 17 0) bb9_2769=true := by decide +kernel
def bb9_2771 : Cover := (.kernel 2 [7,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,1,1] [7,6,4,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1])
theorem cbb9_2771 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) 13 2) 15 2) 0 7) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) 0 7) bb9_2771=true := by decide +kernel
def bb9_2772 : Cover := (.fork 1 3 (.fork 0 8 (.kernel 2 [8,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,1] [8,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]) (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1])) (.four [2,2,2,2,2,2,2,2,2,2,2,2,2,1,1]))
theorem cbb9_2772 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 3 3) 13 2) 15 2) 0 7) 17 1) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 2) bb9_2772=true := by decide +kernel
def bb9_2779 : Cover := (.four [5,3,2,2,2,2,2,2,2,1,1,1,1,1,1])
theorem cbb9_2779 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 13 1) bb9_2779=true := by decide +kernel
def bb9_2782 : Cover := (.kernel 2 [4,3,3,3,3,2,2,2,2,2,2,2,2,2,1,1,1] [7,4,4,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,2])
theorem cbb9_2782 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) 0 7) bb9_2782=true := by decide +kernel
def bb9_2786 : Cover := (.kernel 2 [8,3,3,3,3,2,2,2,2,2,2,2,2,2,2,1,1] [8,3,3,3,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1])
theorem cbb9_2786 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) 1 3) 0 9) 0 8) bb9_2786=true := by decide +kernel
def bb9_2788 : Cover := (.fork 15 1 (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1]) (.four [3,2,2,2,2,2,2,2,2,2,2,2,2,1]))
theorem cbb9_2788 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 0 8) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) 1 3) 0 9) 5 2) bb9_2788=true := by decide +kernel
def bb9_2791 : Cover := (.fork 14 1 (.four [4,3,2,2,2,2,2,2,2,2,1,1,1,1,1]) (.four [3,3,2,2,2,2,2,2,2,2,2,2,1,1]))
theorem cbb9_2791 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 0 8) 0 9) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) 1 3) 0 9) bb9_2791=true := by decide +kernel
def bb9_2794 : Cover := (.fork 0 10 (.fork 5 2 (.four [3,2,2,2,2,2,2,2,2,2,2,2,1,1,1]) (.four [4,3,2,2,2,2,2,2,2,2,2,1,1,1])) (.four [4,3,2,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_2794 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 0 8) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) 1 3) bb9_2794=true := by decide +kernel
def bb9_2799 : Cover := (.fork 17 0 (.four [3,3,2,2,2,2,2,2,2,2,2,2,2]) (.fork 0 8 (.kernel 2 [8,4,3,3,3,2,2,2,2,2,2,2,2,2,1,1,1,1] [8,4,4,3,3,3,2,2,2,2,2,2,2,2,2,2,1,1,1]) (.four [3,3,2,2,2,2,2,2,2,2,2,1,1,1,1])))
theorem cbb9_2799 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 0 8) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 1 4) bb9_2799=true := by decide +kernel
def bb9_2805 : Cover := (.kernel 2 [5,5,3,3,3,2,2,2,2,2,2,2,2,2,1,1,1] [6,6,6,3,3,3,2,2,2,2,2,2,2,2,2,2,2,2,1])
theorem cbb9_2805 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) 0 6) bb9_2805=true := by decide +kernel
def bb9_2806 : Cover := (.fork 0 7 (.kernel 2 [7,5,3,3,3,2,2,2,2,2,2,2,2,2,1,1,1] [7,6,5,3,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1]) (.fork 0 8 (.kernel 2 [8,5,3,3,3,2,2,2,2,2,2,2,2,2,1,1,1] [8,6,5,3,3,3,2,2,2,2,2,2,2,2,2,2,1,1,1]) (.four [4,3,2,2,2,2,2,2,2,2,2,1,1,1])))
theorem cbb9_2806 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 13 2) 1 5) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 3 3) bb9_2806=true := by decide +kernel
def bb9_2813 : Cover := (.four [5,4,2,2,2,2,2,2,1,1,1,1,1,1,1])
theorem cbb9_2813 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 3) 12 1) bb9_2813=true := by decide +kernel
def bb9_2815 : Cover := (.four [3,3,2,2,2,2,2,2,2,2,2,2,2])
theorem cbb9_2815 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) 12 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 3) 17 0) bb9_2815=true := by decide +kernel
def bb9_2817 : Cover := (.fork 5 2 (.fork 0 6 (.kernel 2 [4,4,4,4,3,2,2,2,2,2,2,2,2,2,2,1,1,1] [6,4,4,4,3,2,2,2,2,2,2,2,2,2,2,2,2,2,1]) (.four [4,2,2,2,2,2,2,2,2,2,2,1,1,1,1])) (.kernel 2 [4,4,4,4,3,3,2,2,2,2,2,2,2,1,1,1,1,1] [8,4,4,4,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1]))
theorem cbb9_2817 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) 12 2) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 3) 1 4) bb9_2817=true := by decide +kernel
def bb9_2822 : Cover := (.kernel 2 [5,5,4,4,3,2,2,2,2,2,2,2,2,1,1,1,1,1] [8,6,5,5,3,3,2,2,2,2,2,2,2,2,2,2,1,1,1])
theorem cbb9_2822 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) 12 2) 17 1) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 4 3) bb9_2822=true := by decide +kernel
def bb9_2824 : Cover := (.fork 0 6 (.kernel 2 [4,4,4,4,4,2,2,2,2,2,2,1,1,1,1,1,1] [6,6,6,5,5,2,2,2,2,2,2,2,2,2,2,2,2,1,1]) (.fork 17 0 (.four [6,2,2,2,2,2,2,2,2,2,2,1,1]) (.four [5,2,2,2,2,2,2,2,2,2,1,1,1,1,1])))
theorem cbb9_2824 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 5 2) bb9_2824=true := by decide +kernel
def bb9_2830 : Cover := (.fork 0 6 (.kernel 2 [4,4,4,4,4,3,2,2,2,2,2,1,1,1,1,1,1] [6,6,6,5,5,4,2,2,2,2,2,2,2,2,2,2,2]) (.four [5,4,2,2,2,2,2,2,2,2,1,1,1]))
theorem cbb9_2830 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 16 1) 10 2) 4 3) 3 4) 4 4) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 19 0) 17 0) bb9_2830=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
