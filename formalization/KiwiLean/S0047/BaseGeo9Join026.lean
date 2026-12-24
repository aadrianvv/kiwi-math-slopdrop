import KiwiLean.S0047.BaseGeo9Join024
import KiwiLean.S0047.BaseGeo9Join025
import KiwiLean.S0047.BaseGeo9Part032
import KiwiLean.S0047.BaseGeo9Part033
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_4551 : Cover := .fork 2 6 bb9_4552 bb9_4599
theorem cbb9_4551 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 8 1) bb9_4551=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4552,cbb9_4599⟩
def bb9_4626 : Cover := .fork 0 7 bb9_4627 bb9_4630
theorem cbb9_4626 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 5 3) 9 1) 1 7) bb9_4626=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4627,cbb9_4630⟩
def bb9_4625 : Cover := .fork 1 7 bb9_4626 bb9_4633
theorem cbb9_4625 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 5 3) 9 1) bb9_4625=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4626,cbb9_4633⟩
def bb9_4624 : Cover := .fork 9 1 bb9_4625 bb9_4634
theorem cbb9_4624 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 2 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 5 3) bb9_4624=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4625,cbb9_4634⟩
def bb9_4620 : Cover := .fork 2 6 bb9_4621 bb9_4624
theorem cbb9_4620 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 5 3) bb9_4620=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4621,cbb9_4624⟩
def bb9_4637 : Cover := .fork 9 1 bb9_4638 bb9_4643
theorem cbb9_4637 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 0 7) 6 3) bb9_4637=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4638,cbb9_4643⟩
def bb9_4636 : Cover := .fork 6 3 bb9_4637 bb9_4644
theorem cbb9_4636 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 5 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) 0 7) bb9_4636=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4637,cbb9_4644⟩
def bb9_4635 : Cover := .fork 0 7 bb9_4636 bb9_4647
theorem cbb9_4635 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 5 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) bb9_4635=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4636,cbb9_4647⟩
def bb9_4619 : Cover := .fork 5 3 bb9_4620 bb9_4635
theorem cbb9_4619 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 0 8) bb9_4619=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4620,cbb9_4635⟩
def bb9_4653 : Cover := .fork 0 9 bb9_4654 bb9_4659
theorem cbb9_4653 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 1 7) 5 3) 9 1) bb9_4653=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4654,cbb9_4659⟩
def bb9_4652 : Cover := .fork 9 1 bb9_4653 bb9_4662
theorem cbb9_4652 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 0 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 1 7) 5 3) bb9_4652=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4653,cbb9_4662⟩
def bb9_4651 : Cover := .fork 5 3 bb9_4652 bb9_4663
theorem cbb9_4651 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 0 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) 1 7) bb9_4651=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4652,cbb9_4663⟩
def bb9_4650 : Cover := .fork 1 7 bb9_4651 bb9_4664
theorem cbb9_4650 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) 0 9) (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) bb9_4650=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4651,cbb9_4664⟩
def bb9_4618 : Cover := .fork 0 8 bb9_4619 bb9_4650
theorem cbb9_4618 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 8 2) (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) bb9_4618=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4619,cbb9_4650⟩
def bb9_4550 : Cover := .fork 8 1 bb9_4551 bb9_4618
theorem cbb9_4550 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) (upperCut (upperCut (fun _=>tri 9) 0 10) 7 2) bb9_4550=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4551,cbb9_4618⟩
def bb9_4674 : Cover := .fork 4 3 bb9_4675 bb9_4680
theorem cbb9_4674 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 11 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 0 8) 0 7) bb9_4674=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4675,cbb9_4680⟩
def bb9_4673 : Cover := .fork 0 7 bb9_4674 bb9_4683
theorem cbb9_4673 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 11 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 0 8) bb9_4673=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4674,cbb9_4683⟩
def bb9_4671 : Cover := .fork 11 0 bb9_4672 bb9_4673
theorem cbb9_4671 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 0 8) bb9_4671=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4672,cbb9_4673⟩
def bb9_4690 : Cover := .fork 0 9 bb9_4691 bb9_4696
theorem cbb9_4690 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) 4 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 8 1) 4 4) bb9_4690=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4691,cbb9_4696⟩
def bb9_4701 : Cover := .fork 3 5 bb9_4702 bb9_4707
theorem cbb9_4701 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) 4 4) 4 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 8 1) bb9_4701=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4702,cbb9_4707⟩
def bb9_4689 : Cover := .fork 4 4 bb9_4690 bb9_4701
theorem cbb9_4689 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) 4 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) 8 1) bb9_4689=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4690,cbb9_4701⟩
def bb9_4688 : Cover := .fork 8 1 bb9_4689 bb9_4708
theorem cbb9_4688 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) 4 4) (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) bb9_4688=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4689,cbb9_4708⟩
def bb9_4684 : Cover := .fork 4 3 bb9_4685 bb9_4688
theorem cbb9_4684 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 0 9) (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) bb9_4684=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4685,cbb9_4688⟩
def bb9_4670 : Cover := .fork 0 8 bb9_4671 bb9_4684
theorem cbb9_4670 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) (upperCut (upperCut (fun _=>tri 9) 0 10) 5 3) bb9_4670=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4671,cbb9_4684⟩
def bb9_4713 : Cover := .fork 0 7 bb9_4714 bb9_4719
theorem cbb9_4713 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 5 4) 9 1) 10 1) (upperCut (fun _=>tri 9) 0 10) bb9_4713=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4714,cbb9_4719⟩
def bb9_4711 : Cover := .fork 10 0 bb9_4712 bb9_4713
theorem cbb9_4711 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 5 4) 9 1) (upperCut (fun _=>tri 9) 0 10) bb9_4711=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4712,cbb9_4713⟩
def bb9_4709 : Cover := .fork 9 0 bb9_4710 bb9_4711
theorem cbb9_4709 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) 5 4) (upperCut (fun _=>tri 9) 0 10) bb9_4709=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4710,cbb9_4711⟩
def bb9_4669 : Cover := .fork 5 3 bb9_4670 bb9_4709
theorem cbb9_4669 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) 7 3) (upperCut (fun _=>tri 9) 0 10) bb9_4669=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4670,cbb9_4709⟩
def bb9_4549 : Cover := .fork 7 2 bb9_4550 bb9_4669
theorem cbb9_4549 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) 6 3) (upperCut (fun _=>tri 9) 0 10) bb9_4549=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4550,cbb9_4669⟩
def bb9_4395 : Cover := .fork 6 2 bb9_4396 bb9_4549
theorem cbb9_4395 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 3 5) (upperCut (fun _=>tri 9) 0 10) bb9_4395=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4396,cbb9_4549⟩
def bb9_3847 : Cover := .fork 3 4 bb9_3848 bb9_4395
theorem cbb9_3847 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 1 7) (upperCut (fun _=>tri 9) 0 10) bb9_3847=true := Bool.and_eq_true_iff.mpr ⟨cbb9_3848,cbb9_4395⟩
def bb9_4732 : Cover := .fork 1 7 bb9_4733 bb9_4736
theorem cbb9_4732 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) 0 11) 2 4) bb9_4732=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4733,cbb9_4736⟩
def bb9_4731 : Cover := .fork 2 4 bb9_4732 bb9_4739
theorem cbb9_4731 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) 0 11) bb9_4731=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4732,cbb9_4739⟩
def bb9_4741 : Cover := .fork 0 12 bb9_4742 bb9_4747
theorem cbb9_4741 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) 3 2) bb9_4741=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4742,cbb9_4747⟩
def bb9_4740 : Cover := .fork 3 2 bb9_4741 bb9_4748
theorem cbb9_4740 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) bb9_4740=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4741,cbb9_4748⟩
def bb9_4730 : Cover := .fork 0 11 bb9_4731 bb9_4740
theorem cbb9_4730 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) 16 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) bb9_4730=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4731,cbb9_4740⟩
def bb9_4728 : Cover := .fork 16 0 bb9_4729 bb9_4730
theorem cbb9_4728 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) bb9_4728=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4729,cbb9_4730⟩
def bb9_4726 : Cover := .fork 14 0 bb9_4727 bb9_4728
theorem cbb9_4726 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 13) bb9_4726=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4727,cbb9_4728⟩
def bb9_4751 : Cover := .fork 0 14 bb9_4752 bb9_4755
theorem cbb9_4751 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 15) 3 3) bb9_4751=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4752,cbb9_4755⟩
def bb9_4759 : Cover := .fork 0 14 bb9_4760 bb9_4765
theorem cbb9_4759 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 15) 2 5) bb9_4759=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4760,cbb9_4765⟩
def bb9_4758 : Cover := .fork 2 5 bb9_4759 bb9_4766
theorem cbb9_4758 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 15) bb9_4758=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4759,cbb9_4766⟩
def bb9_4750 : Cover := .fork 3 3 bb9_4751 bb9_4758
theorem cbb9_4750 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 15) bb9_4750=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4751,cbb9_4758⟩
def bb9_4771 : Cover := .fork 0 16 bb9_4772 bb9_4777
theorem cbb9_4771 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 17) 3 2) bb9_4771=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4772,cbb9_4777⟩
def bb9_4770 : Cover := .fork 3 2 bb9_4771 bb9_4778
theorem cbb9_4770 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) 12 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 17) bb9_4770=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4771,cbb9_4778⟩
def bb9_4768 : Cover := .fork 12 0 bb9_4769 bb9_4770
theorem cbb9_4768 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 1 7) 0 11) 10 1) 0 14) 0 16) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 8 1) 5 2) 1 8) 0 17) bb9_4768=true := Bool.and_eq_true_iff.mpr ⟨cbb9_4769,cbb9_4770⟩

end
end KiwiLean.S0047.BaseCert
