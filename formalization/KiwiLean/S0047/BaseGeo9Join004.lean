import KiwiLean.S0047.BaseGeo9Join003
import KiwiLean.S0047.BaseGeo9Part004
import KiwiLean.S0047.BaseGeo9Part005
import KiwiLean.S0047.BaseGeo9Part006
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0746 : Cover := .fork 6 1 bb9_0747 bb9_0750
theorem cbb9_0746 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) 5 2) 0 10) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) bb9_0746=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0747,cbb9_0750⟩
def bb9_0736 : Cover := .fork 1 4 bb9_0737 bb9_0746
theorem cbb9_0736 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) 5 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) bb9_0736=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0737,cbb9_0746⟩
def bb9_0718 : Cover := .fork 0 9 bb9_0719 bb9_0736
theorem cbb9_0718 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) bb9_0718=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0719,cbb9_0736⟩
def bb9_0710 : Cover := .fork 5 1 bb9_0711 bb9_0718
theorem cbb9_0710 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) bb9_0710=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0711,cbb9_0718⟩
def bb9_0708 : Cover := .fork 0 8 bb9_0709 bb9_0710
theorem cbb9_0708 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) bb9_0708=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0709,cbb9_0710⟩
def bb9_0761 : Cover := .fork 1 2 bb9_0762 bb9_0767
theorem cbb9_0761 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) 2 2) 0 9) 1 3) bb9_0761=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0762,cbb9_0767⟩
def bb9_0772 : Cover := .fork 1 4 bb9_0773 bb9_0778
theorem cbb9_0772 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) 0 9) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) 2 2) 0 9) bb9_0772=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0773,cbb9_0778⟩
def bb9_0760 : Cover := .fork 1 3 bb9_0761 bb9_0772
theorem cbb9_0760 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) 2 2) 0 9) bb9_0760=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0761,cbb9_0772⟩
def bb9_0784 : Cover := .fork 1 2 bb9_0785 bb9_0788
theorem cbb9_0784 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) 2 2) 1 3) bb9_0784=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0785,cbb9_0788⟩
def bb9_0783 : Cover := .fork 1 3 bb9_0784 bb9_0791
theorem cbb9_0783 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) 0 9) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) 2 2) bb9_0783=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0784,cbb9_0791⟩
def bb9_0759 : Cover := .fork 0 9 bb9_0760 bb9_0783
theorem cbb9_0759 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) 2 2) bb9_0759=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0760,cbb9_0783⟩
def bb9_0757 : Cover := .fork 0 8 bb9_0758 bb9_0759
theorem cbb9_0757 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) 2 2) bb9_0757=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0758,cbb9_0759⟩
def bb9_0805 : Cover := .fork 0 8 bb9_0806 bb9_0807
theorem cbb9_0805 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) 2 3) 31 1) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) 1 3) bb9_0805=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0806,cbb9_0807⟩
def bb9_0804 : Cover := .fork 1 3 bb9_0805 bb9_0812
theorem cbb9_0804 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) 2 3) 31 1) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) bb9_0804=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0805,cbb9_0812⟩
def bb9_0802 : Cover := .fork 0 7 bb9_0803 bb9_0804
theorem cbb9_0802 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) 2 3) 31 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) bb9_0802=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0803,cbb9_0804⟩
def bb9_0796 : Cover := .fork 31 0 bb9_0797 bb9_0802
theorem cbb9_0796 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) bb9_0796=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0797,cbb9_0802⟩
def bb9_0756 : Cover := .fork 2 2 bb9_0757 bb9_0796
theorem cbb9_0756 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) bb9_0756=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0757,cbb9_0796⟩
def bb9_0754 : Cover := .fork 0 6 bb9_0755 bb9_0756
theorem cbb9_0754 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 33 0) bb9_0754=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0755,cbb9_0756⟩
def bb9_0820 : Cover := .fork 0 8 bb9_0821 bb9_0822
theorem cbb9_0820 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 35 0) 1 3) 34 0) bb9_0820=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0821,cbb9_0822⟩
def bb9_0818 : Cover := .fork 0 6 bb9_0819 bb9_0820
theorem cbb9_0818 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 35 0) 1 3) 34 0) bb9_0818=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0819,cbb9_0820⟩
def bb9_0831 : Cover := .fork 0 8 bb9_0832 bb9_0833
theorem cbb9_0831 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 34 1) 0 6) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 35 0) 1 3) bb9_0831=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0832,cbb9_0833⟩
def bb9_0829 : Cover := .fork 0 7 bb9_0830 bb9_0831
theorem cbb9_0829 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 34 1) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 35 0) 1 3) bb9_0829=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0830,cbb9_0831⟩
def bb9_0827 : Cover := .fork 0 5 bb9_0828 bb9_0829
theorem cbb9_0827 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 34 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 35 0) 1 3) bb9_0827=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0828,cbb9_0829⟩
def bb9_0817 : Cover := .fork 34 0 bb9_0818 bb9_0827
theorem cbb9_0817 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 35 0) 1 3) bb9_0817=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0818,cbb9_0827⟩
def bb9_0839 : Cover := .fork 0 6 bb9_0840 bb9_0841
theorem cbb9_0839 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 35 0) 2 2) bb9_0839=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0840,cbb9_0841⟩
def bb9_0838 : Cover := .fork 2 2 bb9_0839 bb9_0846
theorem cbb9_0838 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 35 0) bb9_0838=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0839,cbb9_0846⟩
def bb9_0816 : Cover := .fork 1 3 bb9_0817 bb9_0838
theorem cbb9_0816 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 35 0) bb9_0816=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0817,cbb9_0838⟩
def bb9_0854 : Cover := .fork 0 8 bb9_0855 bb9_0856
theorem cbb9_0854 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 35 1) 0 5) 0 7) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 1 2) bb9_0854=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0855,cbb9_0856⟩
def bb9_0852 : Cover := .fork 0 7 bb9_0853 bb9_0854
theorem cbb9_0852 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 35 1) 0 5) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 1 2) bb9_0852=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0853,cbb9_0854⟩
def bb9_0850 : Cover := .fork 0 6 bb9_0851 bb9_0852
theorem cbb9_0850 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 35 1) 0 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 1 2) bb9_0850=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0851,cbb9_0852⟩
def bb9_0849 : Cover := .fork 1 2 bb9_0850 bb9_0861
theorem cbb9_0849 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 35 1) 0 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) bb9_0849=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0850,cbb9_0861⟩
def bb9_0847 : Cover := .fork 0 4 bb9_0848 bb9_0849
theorem cbb9_0847 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) 35 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) bb9_0847=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0848,cbb9_0849⟩
def bb9_0815 : Cover := .fork 35 0 bb9_0816 bb9_0847
theorem cbb9_0815 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) 33 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) bb9_0815=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0816,cbb9_0847⟩
def bb9_0753 : Cover := .fork 33 0 bb9_0754 bb9_0815
theorem cbb9_0753 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 30 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) bb9_0753=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0754,cbb9_0815⟩
def bb9_0707 : Cover := .fork 30 0 bb9_0708 bb9_0753
theorem cbb9_0707 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) bb9_0707=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0708,cbb9_0753⟩
def bb9_0870 : Cover := .fork 26 0 bb9_0871 bb9_0874
theorem cbb9_0870 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 25 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 6 1) 27 0) bb9_0870=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0871,cbb9_0874⟩
def bb9_0887 : Cover := .fork 1 3 bb9_0888 bb9_0893
theorem cbb9_0887 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 25 1) 27 1) 0 6) 5 2) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 6 1) bb9_0887=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0888,cbb9_0893⟩
def bb9_0885 : Cover := .fork 0 6 bb9_0886 bb9_0887
theorem cbb9_0885 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 25 1) 27 1) 0 6) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 6 1) bb9_0885=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0886,cbb9_0887⟩
def bb9_0879 : Cover := .fork 5 1 bb9_0880 bb9_0885
theorem cbb9_0879 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 25 1) 27 1) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 6 1) bb9_0879=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0880,cbb9_0885⟩
def bb9_0877 : Cover := .fork 0 5 bb9_0878 bb9_0879
theorem cbb9_0877 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 25 1) 27 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 6 1) bb9_0877=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0878,cbb9_0879⟩
def bb9_0869 : Cover := .fork 27 0 bb9_0870 bb9_0877
theorem cbb9_0869 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 25 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 6 1) bb9_0869=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0870,cbb9_0877⟩
def bb9_0863 : Cover := .fork 25 0 bb9_0864 bb9_0869
theorem cbb9_0863 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 6 1) bb9_0863=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0864,cbb9_0869⟩
def bb9_0899 : Cover := .fork 2 3 bb9_0900 bb9_0905
theorem cbb9_0899 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 6 2) 0 8) 22 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 3) bb9_0899=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0900,cbb9_0905⟩
def bb9_0897 : Cover := .fork 22 0 bb9_0898 bb9_0899
theorem cbb9_0897 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 6 2) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 3) bb9_0897=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0898,cbb9_0899⟩
def bb9_0895 : Cover := .fork 0 7 bb9_0896 bb9_0897
theorem cbb9_0895 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 4 3) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 3) bb9_0895=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0896,cbb9_0897⟩

end
end KiwiLean.S0047.BaseCert
