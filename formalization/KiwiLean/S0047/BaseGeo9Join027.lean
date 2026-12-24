import KiwiLean.S0047.BaseGeo9Join026
import KiwiLean.S0047.BaseGeo9Part033
import KiwiLean.S0047.BaseGeo9Part034
import KiwiLean.S0047.BaseGeo9Part035
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4779 : Cover := .fork 2 3 bb9_4780 bb9_4785
theorem cbb9_4779 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) 0 18) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) bb9_4779=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4780,cbb9_4785⟩
def bb9_4767 : Cover := .fork 0 17 bb9_4768 bb9_4779
theorem cbb9_4767 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) bb9_4767=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4768,cbb9_4779⟩
def bb9_4749 : Cover := .fork 0 15 bb9_4750 bb9_4767
theorem cbb9_4749 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) bb9_4749=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4750,cbb9_4767⟩
def bb9_4725 : Cover := .fork 0 13 bb9_4726 bb9_4749
theorem cbb9_4725 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) bb9_4725=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4726,cbb9_4749⟩
def bb9_4793 : Cover := .fork 0 11 bb9_4794 bb9_4797
theorem cbb9_4793 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) 1 9) 2 4) bb9_4793=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4794,cbb9_4797⟩
def bb9_4792 : Cover := .fork 2 4 bb9_4793 bb9_4800
theorem cbb9_4792 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) 1 9) bb9_4792=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4793,cbb9_4800⟩
def bb9_4802 : Cover := .fork 0 11 bb9_4803 bb9_4808
theorem cbb9_4802 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) 1 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) 3 2) bb9_4802=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4803,cbb9_4808⟩
def bb9_4801 : Cover := .fork 3 2 bb9_4802 bb9_4809
theorem cbb9_4801 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) 1 10) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) bb9_4801=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4802,cbb9_4809⟩
def bb9_4791 : Cover := .fork 1 9 bb9_4792 bb9_4801
theorem cbb9_4791 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 14 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) bb9_4791=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4792,cbb9_4801⟩
def bb9_4789 : Cover := .fork 14 0 bb9_4790 bb9_4791
theorem cbb9_4789 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 0 12) bb9_4789=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4790,cbb9_4791⟩
def bb9_4812 : Cover := .fork 0 13 bb9_4813 bb9_4818
theorem cbb9_4812 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 2 3) 0 14) bb9_4812=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4813,cbb9_4818⟩
def bb9_4811 : Cover := .fork 0 14 bb9_4812 bb9_4821
theorem cbb9_4811 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 0 13) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 2 3) bb9_4811=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4812,cbb9_4821⟩
def bb9_4810 : Cover := .fork 2 3 bb9_4811 bb9_4822
theorem cbb9_4810 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) 0 13) (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) bb9_4810=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4811,cbb9_4822⟩
def bb9_4788 : Cover := .fork 0 12 bb9_4789 bb9_4810
theorem cbb9_4788 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) 12 1) (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) bb9_4788=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4789,cbb9_4810⟩
def bb9_4786 : Cover := .fork 12 0 bb9_4787 bb9_4788
theorem cbb9_4786 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 1 9) (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) bb9_4786=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4787,cbb9_4788⟩
def bb9_4724 : Cover := .fork 1 8 bb9_4725 bb9_4786
theorem cbb9_4724 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) bb9_4724=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4725,cbb9_4786⟩
def bb9_4722 : Cover := .fork 10 0 bb9_4723 bb9_4724
theorem cbb9_4722 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) bb9_4722=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4723,cbb9_4724⟩
def bb9_4828 : Cover := .fork 13 0 bb9_4829 bb9_4830
theorem cbb9_4828 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 13) 1 7) 5 3) bb9_4828=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4829,cbb9_4830⟩
def bb9_4827 : Cover := .fork 5 3 bb9_4828 bb9_4835
theorem cbb9_4827 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 13) 1 7) bb9_4827=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4828,cbb9_4835⟩
def bb9_4826 : Cover := .fork 1 7 bb9_4827 bb9_4840
theorem cbb9_4826 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 13) bb9_4826=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4827,cbb9_4840⟩
def bb9_4850 : Cover := .fork 3 3 bb9_4851 bb9_4856
theorem cbb9_4850 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) 10 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 15) bb9_4850=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4851,cbb9_4856⟩
def bb9_4846 : Cover := .fork 10 0 bb9_4847 bb9_4850
theorem cbb9_4846 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 0 15) bb9_4846=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4847,cbb9_4850⟩
def bb9_4859 : Cover := .fork 0 16 bb9_4860 bb9_4863
theorem cbb9_4859 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 3 3) 0 17) bb9_4859=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4860,cbb9_4863⟩
def bb9_4858 : Cover := .fork 0 17 bb9_4859 bb9_4866
theorem cbb9_4858 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) 0 16) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) 3 3) bb9_4858=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4859,cbb9_4866⟩
def bb9_4857 : Cover := .fork 3 3 bb9_4858 bb9_4867
theorem cbb9_4857 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) 0 16) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) bb9_4857=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4858,cbb9_4867⟩
def bb9_4845 : Cover := .fork 0 15 bb9_4846 bb9_4857
theorem cbb9_4845 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 0 14) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) bb9_4845=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4846,cbb9_4857⟩
def bb9_4825 : Cover := .fork 0 13 bb9_4826 bb9_4845
theorem cbb9_4825 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 8) bb9_4825=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4826,cbb9_4845⟩
def bb9_4870 : Cover := .fork 8 0 bb9_4871 bb9_4874
theorem cbb9_4870 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 9 0) 0 13) bb9_4870=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4871,cbb9_4874⟩
def bb9_4869 : Cover := .fork 0 13 bb9_4870 bb9_4879
theorem cbb9_4869 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 9 0) bb9_4869=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4870,cbb9_4879⟩
def bb9_4885 : Cover := .fork 2 3 bb9_4886 bb9_4891
theorem cbb9_4885 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) 11 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 3 3) bb9_4885=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4886,cbb9_4891⟩
def bb9_4883 : Cover := .fork 11 0 bb9_4884 bb9_4885
theorem cbb9_4883 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 3 3) bb9_4883=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4884,cbb9_4885⟩
def bb9_4894 : Cover := .fork 0 12 bb9_4895 bb9_4900
theorem cbb9_4894 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 9) 2 4) bb9_4894=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4895,cbb9_4900⟩
def bb9_4893 : Cover := .fork 2 4 bb9_4894 bb9_4901
theorem cbb9_4893 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) 1 9) bb9_4893=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4894,cbb9_4901⟩
def bb9_4892 : Cover := .fork 1 9 bb9_4893 bb9_4902
theorem cbb9_4892 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) 3 4) (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) bb9_4892=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4893,cbb9_4902⟩
def bb9_4882 : Cover := .fork 3 3 bb9_4883 bb9_4892
theorem cbb9_4882 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) 9 1) (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) bb9_4882=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4883,cbb9_4892⟩
def bb9_4868 : Cover := .fork 9 0 bb9_4869 bb9_4882
theorem cbb9_4868 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 1 9) (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) bb9_4868=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4869,cbb9_4882⟩
def bb9_4824 : Cover := .fork 1 8 bb9_4825 bb9_4868
theorem cbb9_4824 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) (upperCut (upperCut (fun _=>tri 9) 8 1) 2 5) bb9_4824=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4825,cbb9_4868⟩
def bb9_4907 : Cover := .fork 2 6 bb9_4908 bb9_4913
theorem cbb9_4907 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) 4 3) bb9_4907=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4908,cbb9_4913⟩
def bb9_4920 : Cover := .fork 2 6 bb9_4921 bb9_4924
theorem cbb9_4920 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) 0 12) 0 11) bb9_4920=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4921,cbb9_4924⟩
def bb9_4919 : Cover := .fork 0 11 bb9_4920 bb9_4927
theorem cbb9_4919 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) 0 12) bb9_4919=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4920,cbb9_4927⟩
def bb9_4918 : Cover := .fork 0 12 bb9_4919 bb9_4932
theorem cbb9_4918 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) bb9_4918=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4919,cbb9_4932⟩
def bb9_4906 : Cover := .fork 4 3 bb9_4907 bb9_4918
theorem cbb9_4906 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 1 7) bb9_4906=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4907,cbb9_4918⟩
def bb9_4935 : Cover := .fork 4 3 bb9_4936 bb9_4939
theorem cbb9_4935 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 0 12) 0 11) bb9_4935=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4936,cbb9_4939⟩
def bb9_4934 : Cover := .fork 0 11 bb9_4935 bb9_4944
theorem cbb9_4934 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 8) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) 0 12) bb9_4934=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4935,cbb9_4944⟩
def bb9_4949 : Cover := .fork 2 6 bb9_4950 bb9_4955
theorem cbb9_4949 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 5 3) 2 6) 1 8) 0 13) (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 3 4) 1 8) bb9_4949=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4950,cbb9_4955⟩

end
end KiwiLean.S0047.BaseCert
