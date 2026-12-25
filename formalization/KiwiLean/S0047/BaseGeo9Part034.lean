import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4787 : Cover := (.four [11,9,2,2,1,1,1,1])
theorem cbb9_4787 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 12 0) bb9_4787=true := by decide +kernel
def bb9_4790 : Cover := (.four [11,7,2,2,1,1,1,1,1,1])
theorem cbb9_4790 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) 14 0) bb9_4790=true := by decide +kernel
def bb9_4794 : Cover := (.fork 2 3 (.four [9,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,2,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4794 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) 1 9) 2 4) 0 11) bb9_4794=true := by decide +kernel
def bb9_4797 : Cover := (.fork 2 3 (.four [10,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [12,2,2,2,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4797 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) 1 9) 2 4) bb9_4797=true := by decide +kernel
def bb9_4800 : Cover := (.four [11,3,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4800 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) 1 9) bb9_4800=true := by decide +kernel
def bb9_4803 : Cover := (.fork 1 10 (.fork 2 4 (.four [10,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,4,2,2,1,1,1,1,1,1,1,1,1])) (.four [11,2,2,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4803 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) 3 2) 0 11) bb9_4803=true := by decide +kernel
def bb9_4808 : Cover := (.four [11,2,2,2,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4808 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) 1 10) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) 3 2) bb9_4808=true := by decide +kernel
def bb9_4809 : Cover := (.four [11,3,2,2,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_4809 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) 1 10) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) bb9_4809=true := by decide +kernel
def bb9_4813 : Cover := (.fork 3 2 (.fork 2 2 (.four [11,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [12,2,2,2,1,1,1,1,1,1,1,1,1,1])) (.four [13,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4813 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 2 3) 0 14) 0 13) bb9_4813=true := by decide +kernel
def bb9_4818 : Cover := (.fork 1 10 (.four [12,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [14,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb9_4818 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 0 13) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 2 3) 0 14) bb9_4818=true := by decide +kernel
def bb9_4821 : Cover := (.four [13,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb9_4821 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 0 13) 0 15) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 2 3) bb9_4821=true := by decide +kernel
def bb9_4822 : Cover := (.four [13,2,2,2,1,1,1,1,1,1,1,1,1])
theorem cbb9_4822 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 0 13) 2 4) (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) bb9_4822=true := by decide +kernel
def bb9_4829 : Cover := (.four [11,6,3,3,1,1,1,1,1])
theorem cbb9_4829 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 13) 1 7) 5 3) 13 0) bb9_4829=true := by decide +kernel
def bb9_4830 : Cover := (.fork 3 3 (.fork 16 0 (.four [11,3,3,3,1,1,1,1,1,1,1,1]) (.four [8,3,3,3,1,1,1,1,1,1,1,1,1,1,1])) (.four [10,3,3,3,1,1,1,1,1,1,1,1,1]))
theorem cbb9_4830 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 13) 1 7) 5 3) bb9_4830=true := by decide +kernel
def bb9_4835 : Cover := (.fork 10 0 (.fork 4 4 (.four [11,7,4,4,1,1]) (.four [11,6,5,4,1,1])) (.four [8,5,4,4,1,1,1,1,1,1,1]))
theorem cbb9_4835 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 13) 1 7) bb9_4835=true := by decide +kernel
def bb9_4840 : Cover := (.fork 11 0 (.four [11,6,4,4,1,1,1]) (.fork 13 0 (.four [11,5,4,3,1,1,1,1,1]) (.four [8,4,3,3,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_4840 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 13) bb9_4840=true := by decide +kernel
def bb9_4847 : Cover := (.fork 0 14 (.four [13,5,4,4,1,1]) (.four [15,4,4,3,1,1]))
theorem cbb9_4847 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 15) 10 0) bb9_4847=true := by decide +kernel
def bb9_4851 : Cover := (.fork 0 14 (.fork 1 7 (.four [11,3,3,3,1,1,1,1,1,1,1,1]) (.four [12,3,3,3,1,1,1,1,1,1,1])) (.four [12,3,3,3,1,1,1,1,1,1,1]))
theorem cbb9_4851 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 15) 3 3) bb9_4851=true := by decide +kernel
def bb9_4856 : Cover := (.four [12,4,3,3,1,1,1,1,1,1])
theorem cbb9_4856 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) 10 1) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 15) bb9_4856=true := by decide +kernel
def bb9_4860 : Cover := (.fork 1 7 (.four [13,3,3,3,1,1,1,1,1,1]) (.four [14,3,3,3,1,1,1,1,1]))
theorem cbb9_4860 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 3 3) 0 17) 0 16) bb9_4860=true := by decide +kernel
def bb9_4863 : Cover := (.fork 1 7 (.four [14,3,3,3,1,1,1,1,1]) (.four [15,3,3,3,1,1,1,1]))
theorem cbb9_4863 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) 0 16) 0 17) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 3 3) 0 17) bb9_4863=true := by decide +kernel
def bb9_4866 : Cover := (.four [15,3,3,3,1,1,1,1])
theorem cbb9_4866 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) 0 16) 0 18) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 3 3) bb9_4866=true := by decide +kernel
def bb9_4867 : Cover := (.four [13,4,4,3,1,1,1,1])
theorem cbb9_4867 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) 0 16) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) bb9_4867=true := by decide +kernel
def bb9_4871 : Cover := (.fork 1 10 (.four [11,9,4,4]) (.four [11,10,4,3]))
theorem cbb9_4871 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 9 0) 0 13) 8 0) bb9_4871=true := by decide +kernel
def bb9_4874 : Cover := (.fork 1 10 (.four [11,8,4,4,1]) (.fork 4 3 (.four [11,10,3,3,1]) (.four [11,9,4,3,1])))
theorem cbb9_4874 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 8 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 9 0) 0 13) bb9_4874=true := by decide +kernel
def bb9_4879 : Cover := (.fork 3 3 (.four [14,7,3,3,1]) (.four [14,6,4,3,1]))
theorem cbb9_4879 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 0 14) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 9 0) bb9_4879=true := by decide +kernel
def bb9_4884 : Cover := (.four [11,8,3,3,1,1,1])
theorem cbb9_4884 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 3 3) 11 0) bb9_4884=true := by decide +kernel
def bb9_4886 : Cover := (.fork 0 12 (.fork 0 11 (.four [10,3,3,3,1,1,1,1,1,1,1,1,1]) (.four [11,3,3,3,1,1,1,1,1,1,1,1])) (.four [12,3,3,3,1,1,1,1,1,1,1]))
theorem cbb9_4886 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) 11 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 3 3) 2 3) bb9_4886=true := by decide +kernel
def bb9_4891 : Cover := (.four [11,3,3,3,1,1,1,1,1,1,1,1])
theorem cbb9_4891 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) 11 1) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 3 3) bb9_4891=true := by decide +kernel
def bb9_4895 : Cover := (.fork 0 11 (.fork 5 3 (.four [11,4,3,3,1,1,1,1,1,1,1]) (.four [11,5,4,3,1,1,1,1,1])) (.four [11,4,4,3,1,1,1,1,1,1]))
theorem cbb9_4895 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 9) 2 4) 0 12) bb9_4895=true := by decide +kernel
def bb9_4900 : Cover := (.four [13,4,3,3,1,1,1,1,1])
theorem cbb9_4900 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) 3 4) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 9) 2 4) bb9_4900=true := by decide +kernel
def bb9_4901 : Cover := (.four [11,4,4,3,1,1,1,1,1,1])
theorem cbb9_4901 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) 3 4) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 9) bb9_4901=true := by decide +kernel
def bb9_4902 : Cover := (.four [11,4,4,3,1,1,1,1,1,1])
theorem cbb9_4902 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) 3 4) 1 10) (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) bb9_4902=true := by decide +kernel
def bb9_4908 : Cover := (.fork 0 14 (.fork 0 12 (.four [11,3,3,3,1,1,1,1,1,1,1,1]) (.four [13,3,3,3,1,1,1,1,1,1])) (.four [15,3,3,3,1,1,1,1]))
theorem cbb9_4908 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) 4 3) 2 6) bb9_4908=true := by decide +kernel
def bb9_4913 : Cover := (.fork 0 13 (.fork 3 3 (.four [11,4,3,3,1,1,1,1,1,1,1]) (.four [11,5,3,3,1,1,1,1,1,1])) (.four [14,4,3,3,1,1,1,1]))
theorem cbb9_4913 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) 4 3) bb9_4913=true := by decide +kernel
def bb9_4921 : Cover := (.fork 7 2 (.four [11,5,4,2,1,1,1,1,1,1]) (.four [11,5,4,4,1,1,1,1]))
theorem cbb9_4921 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) 0 12) 0 11) 2 6) bb9_4921=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
