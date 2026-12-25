import KiwiLean.S0047.BaseGeo9Join002
import KiwiLean.S0047.BaseGeo9Part003
import KiwiLean.S0047.BaseGeo9Part004
import KiwiLean.S0047.BaseGeo9Part005
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_0523 : Cover := .fork 0 12 bb9_0524 bb9_0527
theorem cbb9_0523 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 13) bb9_0523=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0524,cbb9_0527⟩
def bb9_0555 : Cover := .fork 2 5 bb9_0556 bb9_0561
theorem cbb9_0555 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 14) 1 6) 14 0) bb9_0555=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0556,cbb9_0561⟩
def bb9_0554 : Cover := .fork 14 0 bb9_0555 bb9_0562
theorem cbb9_0554 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 14) 1 6) bb9_0554=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0555,cbb9_0562⟩
def bb9_0553 : Cover := .fork 1 6 bb9_0554 bb9_0563
theorem cbb9_0553 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 0 14) bb9_0553=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0554,cbb9_0563⟩
def bb9_0573 : Cover := .fork 5 1 bb9_0574 bb9_0577
theorem cbb9_0573 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 1 6) 6 1) 5 2) bb9_0573=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0574,cbb9_0577⟩
def bb9_0572 : Cover := .fork 5 2 bb9_0573 bb9_0580
theorem cbb9_0572 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 1 6) 6 1) bb9_0572=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0573,cbb9_0580⟩
def bb9_0571 : Cover := .fork 6 1 bb9_0572 bb9_0585
theorem cbb9_0571 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 1 6) bb9_0571=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0572,cbb9_0585⟩
def bb9_0567 : Cover := .fork 4 3 bb9_0568 bb9_0571
theorem cbb9_0567 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) 1 6) bb9_0567=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0568,cbb9_0571⟩
def bb9_0566 : Cover := .fork 1 6 bb9_0567 bb9_0588
theorem cbb9_0566 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) bb9_0566=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0567,cbb9_0588⟩
def bb9_0552 : Cover := .fork 0 14 bb9_0553 bb9_0566
theorem cbb9_0552 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 12) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) bb9_0552=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0553,cbb9_0566⟩
def bb9_0522 : Cover := .fork 0 13 bb9_0523 bb9_0552
theorem cbb9_0522 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) bb9_0522=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0523,cbb9_0552⟩
def bb9_0426 : Cover := .fork 0 11 bb9_0427 bb9_0522
theorem cbb9_0426 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 15) bb9_0426=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0427,cbb9_0522⟩
def bb9_0593 : Cover := .fork 0 17 bb9_0594 bb9_0599
theorem cbb9_0593 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 19) 13 0) bb9_0593=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0594,cbb9_0599⟩
def bb9_0601 : Cover := .fork 1 5 bb9_0602 bb9_0607
theorem cbb9_0601 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 19) 2 4) bb9_0601=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0602,cbb9_0607⟩
def bb9_0600 : Cover := .fork 2 4 bb9_0601 bb9_0610
theorem cbb9_0600 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 19) bb9_0600=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0601,cbb9_0610⟩
def bb9_0592 : Cover := .fork 13 0 bb9_0593 bb9_0600
theorem cbb9_0592 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 16) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 0 19) bb9_0592=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0593,cbb9_0600⟩
def bb9_0616 : Cover := .fork 1 5 bb9_0617 bb9_0618
theorem cbb9_0616 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) 0 23) bb9_0616=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0617,cbb9_0618⟩
def bb9_0627 : Cover := .fork 1 3 bb9_0628 bb9_0633
theorem cbb9_0627 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 5 2) 0 24) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) bb9_0627=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0628,cbb9_0633⟩
def bb9_0623 : Cover := .fork 11 0 bb9_0624 bb9_0627
theorem cbb9_0623 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 5 2) 0 24) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) bb9_0623=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0624,cbb9_0627⟩
def bb9_0615 : Cover := .fork 0 23 bb9_0616 bb9_0623
theorem cbb9_0615 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) bb9_0615=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0616,cbb9_0623⟩
def bb9_0613 : Cover := .fork 5 1 bb9_0614 bb9_0615
theorem cbb9_0613 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 13 0) bb9_0613=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0614,cbb9_0615⟩
def bb9_0639 : Cover := .fork 6 1 bb9_0640 bb9_0643
theorem cbb9_0639 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) 15 0) 14 0) bb9_0639=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0640,cbb9_0643⟩
def bb9_0637 : Cover := .fork 5 1 bb9_0638 bb9_0639
theorem cbb9_0637 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) 15 0) 14 0) bb9_0637=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0638,cbb9_0639⟩
def bb9_0636 : Cover := .fork 14 0 bb9_0637 bb9_0646
theorem cbb9_0636 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) 15 0) bb9_0636=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0637,cbb9_0646⟩
def bb9_0651 : Cover := .fork 16 0 bb9_0652 bb9_0657
theorem cbb9_0651 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) bb9_0651=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0652,cbb9_0657⟩
def bb9_0635 : Cover := .fork 15 0 bb9_0636 bb9_0651
theorem cbb9_0635 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) 1 4) bb9_0635=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0636,cbb9_0651⟩
def bb9_0634 : Cover := .fork 1 4 bb9_0635 bb9_0662
theorem cbb9_0634 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 13 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) bb9_0634=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0635,cbb9_0662⟩
def bb9_0612 : Cover := .fork 13 0 bb9_0613 bb9_0634
theorem cbb9_0612 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 3) bb9_0612=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0613,cbb9_0634⟩
def bb9_0672 : Cover := .fork 3 1 bb9_0673 bb9_0676
theorem cbb9_0672 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) 1 6) 4 1) bb9_0672=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0673,cbb9_0676⟩
def bb9_0671 : Cover := .fork 4 1 bb9_0672 bb9_0679
theorem cbb9_0671 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) 1 6) bb9_0671=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0672,cbb9_0679⟩
def bb9_0685 : Cover := .fork 0 20 bb9_0686 bb9_0691
theorem cbb9_0685 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) 0 21) bb9_0685=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0686,cbb9_0691⟩
def bb9_0684 : Cover := .fork 0 21 bb9_0685 bb9_0694
theorem cbb9_0684 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) bb9_0684=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0685,cbb9_0694⟩
def bb9_0670 : Cover := .fork 1 6 bb9_0671 bb9_0684
theorem cbb9_0670 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 3 2) bb9_0670=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0671,cbb9_0684⟩
def bb9_0696 : Cover := .fork 3 3 bb9_0697 bb9_0702
theorem cbb9_0696 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) 2 4) bb9_0696=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0697,cbb9_0702⟩
def bb9_0695 : Cover := .fork 2 4 bb9_0696 bb9_0703
theorem cbb9_0695 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) bb9_0695=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0696,cbb9_0703⟩
def bb9_0669 : Cover := .fork 3 2 bb9_0670 bb9_0695
theorem cbb9_0669 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) 1 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) bb9_0669=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0670,cbb9_0695⟩
def bb9_0665 : Cover := .fork 1 5 bb9_0666 bb9_0669
theorem cbb9_0665 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) bb9_0665=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0666,cbb9_0669⟩
def bb9_0611 : Cover := .fork 2 3 bb9_0612 bb9_0665
theorem cbb9_0611 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 16) 0 20) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) bb9_0611=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0612,cbb9_0665⟩
def bb9_0591 : Cover := .fork 0 19 bb9_0592 bb9_0611
theorem cbb9_0591 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 0 16) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) bb9_0591=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0592,cbb9_0611⟩
def bb9_0425 : Cover := .fork 0 15 bb9_0426 bb9_0591
theorem cbb9_0425 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 17 0) bb9_0425=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0426,cbb9_0591⟩
def bb9_0711 : Cover := .fork 4 1 bb9_0712 bb9_0715
theorem cbb9_0711 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) 5 1) bb9_0711=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0712,cbb9_0715⟩
def bb9_0726 : Cover := .fork 3 2 bb9_0727 bb9_0732
theorem cbb9_0726 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) 0 9) 1 4) bb9_0726=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0727,cbb9_0732⟩
def bb9_0725 : Cover := .fork 1 4 bb9_0726 bb9_0733
theorem cbb9_0725 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) 0 9) bb9_0725=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0726,cbb9_0733⟩
def bb9_0719 : Cover := .fork 6 1 bb9_0720 bb9_0725
theorem cbb9_0719 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) 0 9) bb9_0719=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0720,cbb9_0725⟩
def bb9_0737 : Cover := .fork 6 1 bb9_0738 bb9_0741
theorem cbb9_0737 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 17 1) 0 9) 5 2) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 1 7) 1 5) 0 10) 4 2) 30 0) 1 4) bb9_0737=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0738,cbb9_0741⟩

end
end KiwiLean.S0047.BaseCert
