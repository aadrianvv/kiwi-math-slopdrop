import KiwiLean.S0047.BaseGeo8Join003
import KiwiLean.S0047.BaseGeo8Part005
import KiwiLean.S0047.BaseGeo8Part006
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0749 : Cover := .fork 5 2 bb8_0750 bb8_0751
theorem cbb8_0749 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) 1 6) 1 5) bb8_0749=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0750,cbb8_0751⟩
def bb8_0747 : Cover := .fork 8 1 bb8_0748 bb8_0749
theorem cbb8_0747 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) 1 6) 1 5) bb8_0747=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0748,cbb8_0749⟩
def bb8_0746 : Cover := .fork 1 5 bb8_0747 bb8_0756
theorem cbb8_0746 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) 1 6) bb8_0746=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0747,cbb8_0756⟩
def bb8_0761 : Cover := .fork 2 5 bb8_0762 bb8_0767
theorem cbb8_0761 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 1 7) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) bb8_0761=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0762,cbb8_0767⟩
def bb8_0745 : Cover := .fork 1 6 bb8_0746 bb8_0761
theorem cbb8_0745 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 11 0) bb8_0745=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0746,cbb8_0761⟩
def bb8_0770 : Cover := .fork 1 5 bb8_0771 bb8_0776
theorem cbb8_0770 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 11 1) 6 2) (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) bb8_0770=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0771,cbb8_0776⟩
def bb8_0768 : Cover := .fork 6 1 bb8_0769 bb8_0770
theorem cbb8_0768 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) 11 1) (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) bb8_0768=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0769,cbb8_0770⟩
def bb8_0744 : Cover := .fork 11 0 bb8_0745 bb8_0768
theorem cbb8_0744 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 3 4) (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) bb8_0744=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0745,cbb8_0768⟩
def bb8_0688 : Cover := .fork 3 3 bb8_0689 bb8_0744
theorem cbb8_0688 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) bb8_0688=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0689,cbb8_0744⟩
def bb8_0787 : Cover := .fork 4 2 bb8_0788 bb8_0789
theorem cbb8_0787 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 11 1) bb8_0787=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0788,cbb8_0789⟩
def bb8_0796 : Cover := .fork 1 2 bb8_0797 bb8_0800
theorem cbb8_0796 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 1 3) 2 2) bb8_0796=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0797,cbb8_0800⟩
def bb8_0803 : Cover := .fork 3 2 bb8_0804 bb8_0809
theorem cbb8_0803 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 1 3) bb8_0803=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0804,cbb8_0809⟩
def bb8_0795 : Cover := .fork 2 2 bb8_0796 bb8_0803
theorem cbb8_0795 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) 1 3) bb8_0795=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0796,cbb8_0803⟩
def bb8_0810 : Cover := .fork 2 2 bb8_0811 bb8_0816
theorem cbb8_0810 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) bb8_0810=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0811,cbb8_0816⟩
def bb8_0794 : Cover := .fork 1 3 bb8_0795 bb8_0810
theorem cbb8_0794 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) 11 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) bb8_0794=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0795,cbb8_0810⟩
def bb8_0786 : Cover := .fork 11 1 bb8_0787 bb8_0794
theorem cbb8_0786 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) bb8_0786=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0787,cbb8_0794⟩
def bb8_0780 : Cover := .fork 9 1 bb8_0781 bb8_0786
theorem cbb8_0780 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) 1 4) bb8_0780=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0781,cbb8_0786⟩
def bb8_0819 : Cover := .fork 14 0 bb8_0820 bb8_0825
theorem cbb8_0819 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 5) 7 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) bb8_0819=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0820,cbb8_0825⟩
def bb8_0817 : Cover := .fork 7 1 bb8_0818 bb8_0819
theorem cbb8_0817 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 1 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) bb8_0817=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0818,cbb8_0819⟩
def bb8_0779 : Cover := .fork 1 4 bb8_0780 bb8_0817
theorem cbb8_0779 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 16 0) bb8_0779=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0780,cbb8_0817⟩
def bb8_0840 : Cover := .fork 2 2 bb8_0841 bb8_0846
theorem cbb8_0840 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 3 2) 1 3) bb8_0840=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0841,cbb8_0846⟩
def bb8_0834 : Cover := .fork 1 2 bb8_0835 bb8_0840
theorem cbb8_0834 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 3 2) 1 3) bb8_0834=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0835,cbb8_0840⟩
def bb8_0849 : Cover := .fork 1 4 bb8_0850 bb8_0855
theorem cbb8_0849 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 3 2) bb8_0849=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0850,cbb8_0855⟩
def bb8_0833 : Cover := .fork 1 3 bb8_0834 bb8_0849
theorem cbb8_0833 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 3 2) bb8_0833=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0834,cbb8_0849⟩
def bb8_0857 : Cover := .fork 5 2 bb8_0858 bb8_0861
theorem cbb8_0857 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) 1 3) bb8_0857=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0858,cbb8_0861⟩
def bb8_0856 : Cover := .fork 1 3 bb8_0857 bb8_0864
theorem cbb8_0856 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) bb8_0856=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0857,cbb8_0864⟩
def bb8_0832 : Cover := .fork 3 2 bb8_0833 bb8_0856
theorem cbb8_0832 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) 2 3) bb8_0832=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0833,cbb8_0856⟩
def bb8_0831 : Cover := .fork 2 3 bb8_0832 bb8_0869
theorem cbb8_0831 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 19 0) bb8_0831=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0832,cbb8_0869⟩
def bb8_0879 : Cover := .fork 1 2 bb8_0880 bb8_0883
theorem cbb8_0879 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 21 0) 1 3) 2 2) bb8_0879=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0880,cbb8_0883⟩
def bb8_0878 : Cover := .fork 2 2 bb8_0879 bb8_0886
theorem cbb8_0878 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 21 0) 1 3) bb8_0878=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0879,cbb8_0886⟩
def bb8_0877 : Cover := .fork 1 3 bb8_0878 bb8_0889
theorem cbb8_0877 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 5 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 21 0) bb8_0877=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0878,cbb8_0889⟩
def bb8_0875 : Cover := .fork 5 1 bb8_0876 bb8_0877
theorem cbb8_0875 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 21 0) bb8_0875=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0876,cbb8_0877⟩
def bb8_0893 : Cover := .fork 2 1 bb8_0894 bb8_0897
theorem cbb8_0893 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 4 1) 1 2) bb8_0893=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0894,cbb8_0897⟩
def bb8_0900 : Cover := .fork 2 2 bb8_0901 bb8_0906
theorem cbb8_0900 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 1 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 4 1) bb8_0900=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0901,cbb8_0906⟩
def bb8_0892 : Cover := .fork 1 2 bb8_0893 bb8_0900
theorem cbb8_0892 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 4 1) bb8_0892=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0893,cbb8_0900⟩
def bb8_0910 : Cover := .fork 6 1 bb8_0911 bb8_0914
theorem cbb8_0910 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) 1 2) bb8_0910=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0911,cbb8_0914⟩
def bb8_0917 : Cover := .fork 2 2 bb8_0918 bb8_0923
theorem cbb8_0917 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 4 2) 1 3) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) bb8_0917=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0918,cbb8_0923⟩
def bb8_0909 : Cover := .fork 1 2 bb8_0910 bb8_0917
theorem cbb8_0909 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 4 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) bb8_0909=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0910,cbb8_0917⟩
def bb8_0891 : Cover := .fork 4 1 bb8_0892 bb8_0909
theorem cbb8_0891 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 1 3) bb8_0891=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0892,cbb8_0909⟩
def bb8_0926 : Cover := .fork 3 1 bb8_0927 bb8_0930
theorem cbb8_0926 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 2 2) 1 4) bb8_0926=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0927,cbb8_0930⟩
def bb8_0925 : Cover := .fork 1 4 bb8_0926 bb8_0933
theorem cbb8_0925 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 1 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) 2 2) bb8_0925=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0926,cbb8_0933⟩
def bb8_0924 : Cover := .fork 2 2 bb8_0925 bb8_0938
theorem cbb8_0924 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) 1 4) (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) bb8_0924=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0925,cbb8_0938⟩
def bb8_0890 : Cover := .fork 1 3 bb8_0891 bb8_0924
theorem cbb8_0890 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) 21 1) (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) bb8_0890=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0891,cbb8_0924⟩
def bb8_0874 : Cover := .fork 21 0 bb8_0875 bb8_0890
theorem cbb8_0874 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) 19 1) (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) bb8_0874=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0875,cbb8_0890⟩
def bb8_0830 : Cover := .fork 19 0 bb8_0831 bb8_0874
theorem cbb8_0830 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 13 1) 16 1) (upperCut (upperCut (fun _=>tri 8) 0 8) 1 5) bb8_0830=true := Bool.and_eq_true_iff.mpr ⟨cbb8_0831,cbb8_0874⟩

end
end KiwiLean.S0047.BaseCert
